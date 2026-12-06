import SectorLisp.MeterBudgets
import SectorLisp.GcMoveChecks

namespace SectorLisp.Word.Traced
open C Metered

/-- Two reads of the Fields operation in the word procedure model. The
machine refinement must account for its own primitive load instructions. -/
def fieldAccess (x p q : Int) : List Access := [.read x p, .read (x + 1) q]

inductive BuildTree : State → Value → State → Int → Meter → List Access → Prop where
  | atom (st s) : BuildTree st (.atom s) st (s : Int) (enter (idle st.cx)) []
  | cons {st st1 st2 x y p q mp mq ap aq} :
      BuildTree st x st1 p mp ap → BuildTree st1 y st2 q mq aq →
      BuildTree st (.cons x y) (alloc st2 p q) (st2.cx - 2)
        (enter (seq mp (seq mq (consMeter st2.cx))))
        (ap ++ aq ++ consAccess st2.cx p q)

inductive Assoc (m : Memory) (x : Int) : Int → Int → Nat → List Access → Prop where
  | nil : Assoc m x 0 0 1 []
  | hit {env binding tail value} : Fields m env binding tail → Fields m binding x value →
      Assoc m x env value 2 (fieldAccess env binding tail ++ fieldAccess binding x value)
  | miss {env binding tail key value result frames accesses} :
      Fields m env binding tail → Fields m binding key value → x ≠ key →
      Assoc m x tail result frames accesses → Assoc m x env result (frames + 1)
        (fieldAccess env binding tail ++ fieldAccess binding key value ++ accesses)

inductive Pairlis : State → Int → Int → Int → State → Int → Meter → List Access → Prop where
  | nil (st args env) : Pairlis st 0 args env st env (enter (idle st.cx)) []
  | bindingFirst {st st1 st2 params args env p ps q qs tail meter accesses} :
      Fields st.memory params p ps → Fields st.memory args q qs → st1 = alloc st p q →
      Pairlis st1 ps qs env st2 tail meter accesses →
      Pairlis st params args env (alloc st2 (st.cx - 2) tail) (st2.cx - 2)
        (enter (seq (consMeter st.cx) (seq meter (consMeter st2.cx))))
        (fieldAccess params p ps ++ fieldAccess args q qs ++ consAccess st.cx p q ++
          accesses ++ consAccess st2.cx (st.cx - 2) tail)
  | tailFirst {st st1 params args env p ps q qs tail meter accesses} :
      Fields st.memory params p ps → Fields st.memory args q qs →
      Pairlis st ps qs env st1 tail meter accesses →
      Pairlis st params args env (alloc (alloc st1 p q) (st1.cx - 2) tail) (st1.cx - 4)
        (enter (seq meter (seq (consMeter st1.cx) (consMeter (st1.cx - 2)))))
        (fieldAccess params p ps ++ fieldAccess args q qs ++ accesses ++
          consAccess st1.cx p q ++ consAccess (st1.cx - 2) (st1.cx - 2) tail)

/-- Heap-tree reads for the existing object PRINT observation. Character output,
interned symbol strings and environment transitions remain separate. -/
inductive ReadTree (m : Memory) : Int → Value → List Access → Prop where
  | atom (s : Nat) : ReadTree m s (.atom s) []
  | cons {x p q u v ap aq} : Fields m x p q → ReadTree m p u ap → ReadTree m q v aq →
      ReadTree m x (.cons u v) (fieldAccess x p q ++ ap ++ aq)

inductive Collect (mark : Nat) : State → Int → State → Int → Meter → List Access → Prop where
  | run {st x out gcEvents moveEvents peak} {count : Nat} :
      GcRun mark (frontier mark - st.cx) st.memory st.cx x out gcEvents peak →
      out.cx = st.cx - 2 * (count : Int) →
      MoveRun (2 * count) out.memory (frontier mark) st.cx
        (move (2 * count) out.memory (frontier mark) st.cx) moveEvents →
      Collect mark st x
        ⟨(move (2 * count) out.memory (frontier mark) st.cx).memory,
          frontier mark - 2 * (count : Int)⟩ out.root
        (collectMeter st.cx out.cx (frontier mark) count peak) (gcEvents ++ moveEvents)

theorem buildTree_erases {st v st' p meter accesses}
    (run : BuildTree st v st' p meter accesses) : Metered.BuildTree st v st' p meter := by
  induction run with
  | atom st s => exact .atom st s
  | cons hp hq ihp ihq => exact .cons ihp ihq

theorem assoc_erases {m x env result frames accesses}
    (run : Assoc m x env result frames accesses) : Metered.Assoc m x env result frames := by
  induction run with
  | nil => exact .nil
  | hit fields binding => exact .hit fields binding
  | miss fields binding different rest ih => exact .miss fields binding different ih

theorem pairlis_erases {st params args env st' result meter accesses}
    (run : Pairlis st params args env st' result meter accesses) :
    Metered.Pairlis st params args env st' result meter := by
  induction run with
  | nil st args env => exact .nil st args env
  | bindingFirst fp fq allocated rest ih => exact .bindingFirst fp fq allocated ih
  | tailFirst fp fq rest ih => exact .tailFirst fp fq ih

theorem readTree_erases {m x v accesses} (run : ReadTree m x v accesses) : CRepresents m x v := by
  induction run with
  | atom s => exact .atom s
  | cons fields hp hq ihp ihq =>
    rw [← fields.2.1] at ihp
    rw [← fields.2.2] at ihq
    exact .cons fields.1 ihp ihq

theorem collect_erases {mark st x st' result meter accesses}
    (run : Collect mark st x st' result meter accesses) : Metered.Collect mark st x st' result meter := by
  cases run with
  | run gc counter moved => exact .run gc counter

theorem buildTree_covered {st v st' p meter} (run : Metered.BuildTree st v st' p meter) :
    ∃ accesses, BuildTree st v st' p meter accesses := by
  induction run with
  | atom st s => exact ⟨_, .atom st s⟩
  | cons hp hq ihp ihq =>
    obtain ⟨ap, hp'⟩ := ihp
    obtain ⟨aq, hq'⟩ := ihq
    exact ⟨_, .cons hp' hq'⟩

theorem assoc_covered {m x env result frames} (run : Metered.Assoc m x env result frames) :
    ∃ accesses, Assoc m x env result frames accesses := by
  induction run with
  | nil => exact ⟨_, .nil⟩
  | hit fields binding => exact ⟨_, .hit fields binding⟩
  | miss fields binding different rest ih =>
    obtain ⟨accesses, rest'⟩ := ih
    exact ⟨_, .miss fields binding different rest'⟩

theorem pairlis_covered {st params args env st' result meter}
    (run : Metered.Pairlis st params args env st' result meter) :
    ∃ accesses, Pairlis st params args env st' result meter accesses := by
  induction run with
  | nil st args env => exact ⟨_, .nil st args env⟩
  | bindingFirst fp fq allocated rest ih =>
    obtain ⟨accesses, rest'⟩ := ih
    exact ⟨_, .bindingFirst fp fq allocated rest'⟩
  | tailFirst fp fq rest ih =>
    obtain ⟨accesses, rest'⟩ := ih
    exact ⟨_, .tailFirst fp fq rest'⟩

theorem readTree_covered {m x v} (tree : CRepresents m x v) :
    ∃ accesses, ReadTree m x v accesses := by
  induction tree with
  | atom s => exact ⟨_, .atom s⟩
  | cons negative hp hq ihp ihq =>
    obtain ⟨ap, hp'⟩ := ihp
    obtain ⟨aq, hq'⟩ := ihq
    exact ⟨_, .cons ⟨negative, rfl, rfl⟩ hp' hq'⟩

theorem collect_covered {mark st x st' result meter}
    (run : Metered.Collect mark st x st' result meter) :
    ∃ accesses, Collect mark st x st' result meter accesses := by
  cases run with
  | @run st x out gcEvents peak count gc counter =>
    obtain ⟨moveEvents, moved⟩ := moveRun_exists (2 * count) out.memory (frontier mark) st.cx
    exact ⟨_, .run gc counter moved⟩

end SectorLisp.Word.Traced

#print axioms SectorLisp.Word.Traced.buildTree_erases
#print axioms SectorLisp.Word.Traced.assoc_erases
#print axioms SectorLisp.Word.Traced.pairlis_erases
#print axioms SectorLisp.Word.Traced.readTree_erases
#print axioms SectorLisp.Word.Traced.collect_erases
#print axioms SectorLisp.Word.Traced.buildTree_covered
#print axioms SectorLisp.Word.Traced.assoc_covered
#print axioms SectorLisp.Word.Traced.pairlis_covered
#print axioms SectorLisp.Word.Traced.readTree_covered
#print axioms SectorLisp.Word.Traced.collect_covered
