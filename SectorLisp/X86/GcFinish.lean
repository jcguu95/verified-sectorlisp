import SectorLisp.X86.GcContinue

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Actual post-cdr continuation: restore mapped car, allocate a scratch Cons,
adjust its returned AX to its eventual destination, and return to the caller. -/
def gcFinish1 (st : State) := execute (.pop .di) 1 st
def gcFinish2 (st : State) := execute (.callRelative (BitVec.ofNat 16 0xffac)) 3 (gcFinish1 st)
def gcFinish8 (st : State) := cons6 (gcFinish2 st)
def gcFinish11 (st : State) := gcAdjust3 (gcFinish8 st)

private theorem gc_finish_window_pop :
    decode ((List.range 6).map (fun i => binaryByte (320+i))) = some (.pop .di,1) := by decide
private theorem gc_finish_window_call :
    decode ((List.range 6).map (fun i => binaryByte (321+i))) =
      some (.callRelative (BitVec.ofNat 16 0xffac),3) := by decide

private theorem word_add_sub_cancel (x y : Word) : x+y-y=x := by
  apply BitVec.eq_of_toNat_eq
  have xb := x.isLt
  have yb := y.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  omega

macro "gc_finish_entry_simp" : tactic => `(tactic| simp [gcFinish1, gcFinish2,
  execute, setReg, setIp, storeWord, setMemory, readOperand, BitVec.add_assoc, word_add_sub_cancel])

/-- Restoring and passing the car to Cons changes DI, while the PUSH inside
CALL restores the original SP. It has not allocated a heap cell yet. -/
theorem gc_finish_entry_regs (st : State) (r : Reg) : (gcFinish2 st).regs r =
    if r = .di then loadWord st .ss (st.regs .sp) else st.regs r := by
  cases r <;> gc_finish_entry_simp

/-- State-transition composition; this introduces no summarized CPU action. -/
theorem Steps.append {n m : Nat} {st middle out : State}
    (first : Steps n st middle) (second : Steps m middle out) : Steps (n+m) st out := by
  induction n generalizing st with
  | zero => cases first; simpa only [Nat.zero_add] using second
  | succ n ih =>
    cases first with
    | succ instruction tail =>
      have joined := Steps.succ instruction (ih tail)
      simpa only [Nat.add_assoc, Nat.add_comm 1 m] using joined

/-- Any caller byte below the heap survives all four actual Cons field stores.
This is a byte frame, rather than only the Cons return-word frame. -/
theorem cons_low_byte_frame {st : State} (layout : ConsLayout st) {p : Address}
    (low : p.toNat < 64512) : (cons6 st).memory p = st.memory p := by
  obtain ⟨first, second, stack⟩ := cons_layout_addresses layout
  have lo := layout.heapLower
  have hi := layout.heapUpper
  have fn := address_next_toNat (a := consFirst st) (by rw [first]; omega)
  have sn := address_next_toNat (a := consSecond st) (by rw [second]; omega)
  have f : p ≠ consFirst st := by intro eq; have := congrArg BitVec.toNat eq; omega
  have f1 : p ≠ consFirst st + 1 := by intro eq; have n := congrArg BitVec.toNat eq; rw [fn] at n; omega
  have s : p ≠ consSecond st := by intro eq; have := congrArg BitVec.toNat eq; omega
  have s1 : p ≠ consSecond st + 1 := by intro eq; have n := congrArg BitVec.toNat eq; rw [sn] at n; omega
  change (cons3 st).memory p = st.memory p
  rw [cons3_memory, write16_frame s s1, write16_frame f f1]

/-- The concrete eleven fetched instructions allocate the correct staged cell
and compute its returned mapped pointer. Inputs are the actual two recursive
results at the saved-word/AX interface; no successful GC postcondition is assumed. -/
theorem gc_finish_runtime {st : State} {h : Heap} {mark base next : Nat}
    (heap : StagedHeap st h mark base next) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 320) (resources : GcCdrResources st) (bx : st.regs .bx = 2)
    (room : next+1 < 8192) {p q : Ptr}
    (car : loadWord st .ss (st.regs .sp) = encodeGcPtr mark base p)
    (cdr : st.regs .ax = encodeGcPtr mark base q)
    (hp : PtrInHeap next p) (hq : PtrInHeap next q)
    (ap : C.Allowed mark base next p) (aq : C.Allowed mark base next q)
    (si : st.regs .si = encodeCell base) (dx : st.regs .dx = encodeCell mark) :
    Steps 11 st (gcFinish11 st) ∧
    StagedHeap (gcFinish11 st) (write h next (p,q)) mark base (next+1) ∧
    RuntimeCodeLoaded (gcFinish11 st) ∧
    (gcFinish11 st).regs .ax = encodeGcPtr mark base (.cell next) := by
  have ip1 : (gcFinish1 st).ip = 321 := by
    change st.ip+1=321; rw [entry]; rfl
  have ip2 : (gcFinish2 st).ip = 240 := by
    change (gcFinish1 st).ip+3+BitVec.ofNat 16 0xffac=240; rw [ip1]; rfl
  have stage1 : StagedHeap (gcFinish1 st) h mark base next := stagedHeap_frame heap rfl rfl rfl
  have code1 : RuntimeCodeLoaded (gcFinish1 st) := loaded
  have sp1 : (gcFinish1 st).regs .sp - BitVec.ofNat 16 2 = st.regs .sp := by gc_finish_entry_simp
  have stack1 : StackWordLayout (gcFinish1 st) ((gcFinish1 st).regs .sp-BitVec.ofNat 16 2) := by
    rw [sp1]
    exact ⟨resources.cs, resources.ss, by have := resources.lower; omega, by have := resources.upper; omega⟩
  have stage2 : StagedHeap (gcFinish2 st) h mark base next :=
    call_stagedHeap stage1 stack1 (BitVec.ofNat 16 0xffac) 3
  have code2 : RuntimeCodeLoaded (gcFinish2 st) := call_runtime_loaded code1 stack1 (BitVec.ofNat 16 0xffac) 3
  have reg2 := gc_finish_entry_regs st
  have layout : ConsLayout (gcFinish2 st) := by
    apply stagedHeap_cons_layout stage2 room
    · exact resources.cs
    · exact resources.ss
    · simpa [gc_finish_entry_regs] using bx
    · simpa [gc_finish_entry_regs] using (show 512 ≤ (st.regs .sp).toNat from by have := resources.lower; omega)
    · simpa [gc_finish_entry_regs] using (show (st.regs .sp).toNat+1 < 32768 from by have := resources.upper; omega)
  have space := cons_space_of_layout layout
  have car2 : (gcFinish2 st).regs .di = encodeGcPtr mark base p := (reg2 .di).trans car
  have cdr2 : (gcFinish2 st).regs .ax = encodeGcPtr mark base q := (reg2 .ax).trans cdr
  have stage8 := cons_stagedHeap stage2 layout room car2 cdr2 hp hq ap aq
  have code8 : RuntimeCodeLoaded (gcFinish8 st) := (cons_runtime_loaded code2 space).2.2.2.2.2
  have ip8 : (gcFinish8 st).ip = 324 := by
    have callword : loadWord (gcFinish2 st) .ss ((gcFinish2 st).regs .sp) = 324 := by
      change read16 (write16 (gcFinish1 st).memory
        (physical ((gcFinish1 st).segments .ss) ((gcFinish1 st).regs .sp-BitVec.ofNat 16 2))
        ((gcFinish1 st).ip+3)) (physical ((gcFinish1 st).segments .ss) ((gcFinish1 st).regs .sp-BitVec.ofNat 16 2))=324
      rw [write16_at, ip1]; rfl
    exact (cons_return space).trans callword
  have phaseSteps : Steps 2 st (gcFinish2 st) :=
    .succ (step_runtime_loaded loaded 320 entry (by decide) gc_finish_window_pop)
      (.succ (step_runtime_loaded code1 321 ip1 (by decide) gc_finish_window_call) (.zero _))
  have consSteps := cons_runtime_steps code2 ip2 space
  have adjustSteps := gc_adjust_runtime_steps code8 ip8
  have joined := (phaseSteps.append consSteps).append adjustSteps
  refine ⟨joined, stagedHeap_frame stage8 rfl rfl (gc_adjust_regs _ .cx), code8, ?_⟩
  simpa [gcFinish11, gcFinish8, gc_adjust_regs, cons6_regs,
    gc_finish_entry_regs, heap.frontier, si, dx] using
    gc_adjust_pointer heap.order heap.lower heap.capacity


/-- Endpoint register frame for all eleven actions, including both returns. -/
theorem gc_finish_regs (st : State) (r : Reg) : (gcFinish11 st).regs r =
    match r with
    | .ax => st.regs .cx - st.regs .si + st.regs .dx
    | .cx => st.regs .cx + 4
    | .di => st.regs .ax
    | .sp => st.regs .sp + 4
    | _ => st.regs r := by
  cases r <;> simp [gcFinish11, gcFinish8, gc_adjust_regs, cons6_regs,
    gc_finish_entry_regs, BitVec.add_assoc,BitVec.ofNat_add_ofNat]

theorem gc_finish_call_memory (st : State) (entry : st.ip = 320) :
    (gcFinish2 st).memory = write16 st.memory
      (physical (st.segments .ss) (st.regs .sp)) 324 := by
  gc_finish_entry_simp
  rw [entry,show (320 : Word)+BitVec.ofNat 16 4=BitVec.ofNat 16 324 from by decide]

/-- Caller bytes above the current saved-car word and below the heap survive
CALL, the two Cons words, and both RETs. -/
theorem gc_finish_upper_byte {st : State} (entry : st.ip = 320)
    (resources : GcCdrResources st) (layout : ConsLayout (gcFinish2 st)) {p : Address}
    (above : 31744 + (st.regs .sp).toNat + 1 < p.toNat)
    (belowHeap : p.toNat < 64512) : (gcFinish11 st).memory p = st.memory p := by
  have lower := resources.lower
  have upper := resources.upper
  have stack : StackWordLayout st (st.regs .sp) :=
    ⟨resources.cs, resources.ss, by omega, by omega⟩
  have first : p ≠ physical (st.segments .ss) (st.regs .sp) := by
    intro eq; have n := congrArg BitVec.toNat eq
    rw [resources.ss, physical_boot_toNat] at n; omega
  have second : p ≠ physical (st.segments .ss) (st.regs .sp) + 1 := by
    intro eq; have n := congrArg BitVec.toNat eq
    rw [address_next_toNat (stack_word_bounds stack).2, resources.ss, physical_boot_toNat] at n; omega
  change (cons6 (gcFinish2 st)).memory p = st.memory p
  rw [cons_low_byte_frame layout belowHeap, gc_finish_call_memory st entry,
    write16_frame first second]

/-- The final RET reads the preserved caller word above the saved car. This
excludes assuming that recursive copying somehow returns to the right caller. -/
theorem gc_finish_return {st : State} (entry : st.ip = 320)
    (resources : GcCdrResources st) (layout : ConsLayout (gcFinish2 st)) :
    (gcFinish11 st).ip = loadWord st .ss (st.regs .sp+BitVec.ofNat 16 2) := by
  have lower := resources.lower
  have upper := resources.upper
  have offset : (st.regs .sp+BitVec.ofNat 16 2).toNat = (st.regs .sp).toNat+2 := by
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  let a := physical (st.segments .ss) (st.regs .sp+BitVec.ofNat 16 2)
  have point : a.toNat = 31744+(st.regs .sp).toNat+2 := by
    rw [show a = physical (st.segments .ss) (st.regs .sp+BitVec.ofNat 16 2) from rfl,
      resources.ss, physical_boot_toNat, offset]
    omega
  have next : (a+1).toNat = a.toNat+1 := address_next_toNat (by omega)
  have first := gc_finish_upper_byte entry resources layout (p := a) (by omega) (by omega)
  have second := gc_finish_upper_byte entry resources layout (p := a+1) (by omega) (by omega)
  have sp8 : (gcFinish8 st).regs .sp = st.regs .sp+BitVec.ofNat 16 2 := by
    simp [gcFinish8, cons6_regs, gc_finish_entry_regs]
  rw [show gcFinish11 st = gcAdjust3 (gcFinish8 st) from rfl, gc_adjust_return, sp8]
  change read16 (gcFinish8 st).memory a = read16 st.memory a
  unfold read16
  rw [show (gcFinish8 st).memory a = (gcFinish11 st).memory a from rfl,
    show (gcFinish8 st).memory (a+1) = (gcFinish11 st).memory (a+1) from rfl, first, second]

end SectorLisp.X86

#print axioms SectorLisp.X86.gc_finish_entry_regs
#print axioms SectorLisp.X86.Steps.append
#print axioms SectorLisp.X86.cons_low_byte_frame
#print axioms SectorLisp.X86.gc_finish_runtime

#print axioms SectorLisp.X86.gc_finish_regs
#print axioms SectorLisp.X86.gc_finish_call_memory
#print axioms SectorLisp.X86.gc_finish_upper_byte
#print axioms SectorLisp.X86.gc_finish_return
