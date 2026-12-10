import SectorLisp.Intel8086.TimingEncodedLookup

namespace SectorLisp.Intel8086.TimingRows.Remaining12Audit

/-- Independently transcribed expected source cells. These are test data,
not an API for selecting a compiler/runtime timing row. No expected value is
computed by invoking reference/findReference/lookup. -/
structure ExpectedSource where
  family : Family
  form : Form
  clocks : ClocksExpr
  transfers : TransfersExpr
  bytes : BytesExpr
  flags : FlagEffects
  pdfPage : Nat
  pageSHA : String

def sameNominalCells (expected : ExpectedSource) (actual : ReferenceRow) : Bool :=
  decide (actual.clocks = expected.clocks ∧ actual.transfers = expected.transfers ∧
    actual.bytes = expected.bytes ∧ actual.flags = expected.flags)

def exactSource (expected : ExpectedSource) (actual : ReferenceRow) : Bool :=
  sameNominalCells expected actual && decide (actual.family = expected.family ∧
    actual.form = expected.form ∧ actual.pdfPage = expected.pdfPage ∧
    actual.pageBodySHA256 = expected.pageSHA)

def checkExternal (expected : ExpectedSource) (cause : InterruptControl.Cause) : Bool :=
  match lookupExternal cause with
  | .ok actual => exactSource expected actual
  | .error _ => false

def checkPrefix (expected : ExpectedSource) (rawPrefix : RawPrefix) : Bool :=
  match lookupPrefix rawPrefix with
  | .ok actual => exactSource expected actual
  | .error _ => false

/-- Alias source spelling must exist as its own exact transcription, while
actual opcode/F3 classification uses the canonical spelling and matching
nominal cells. Aliases are not additional distinct encodings. -/
def checkAlias (expected : ExpectedSource) (canonical : Family)
    (input : List Byte) : Bool :=
  let literalSource := match findReference expected.family expected.form with
    | some actual => exactSource expected actual
    | none => false
  let encoded := match lookupReported input with
    | .ok actual => sameNominalCells expected actual.row &&
        decide (actual.row.family = canonical ∧ actual.row.form = expected.form)
    | .error _ => false
  literalSource && encoded

def checkPrefixAlias (expected : ExpectedSource) (canonical : Family)
    (rawPrefix : RawPrefix) : Bool :=
  let literalSource := match findReference expected.family expected.form with
    | some actual => exactSource expected actual
    | none => false
  let raw := match lookupPrefix rawPrefix with
    | .ok actual => sameNominalCells expected actual &&
        decide (actual.family = canonical ∧ actual.form = expected.form)
    | .error _ => false
  literalSource && raw

/-- T221-P79-INTR-1; exact raw page SHA below. -/
def expectedexternalINTR : ExpectedSource := {
  family := .INTR
  form := .no_operands
  clocks := .fixed 61
  transfers := .fixed 7
  bytes := .notApplicable
  flags := ⟨.blank, .blank, .clear, .clear, .blank, .blank, .blank, .blank, .blank⟩
  pdfPage := 79
  pageSHA := "3c619415cc56fbf9ef5a0fae825fc79ec1a805f663fa43f31b172567a91d19f5" }

/-- T221-P83-NMI-1; exact raw page SHA below. -/
def expectedexternalNMI : ExpectedSource := {
  family := .NMI
  form := .no_operands
  clocks := .fixed 50
  transfers := .fixed 5
  bytes := .notApplicable
  flags := ⟨.blank, .blank, .clear, .clear, .blank, .blank, .blank, .blank, .blank⟩
  pdfPage := 83
  pageSHA := "6aff1be573c228bfe561648d3a5b15b46c310463e23aed44f95ff630089dcb15" }

/-- T221-P89-SINGLE_STEP-1; exact raw page SHA below. -/
def expectedexternalSingleStep : ExpectedSource := {
  family := .SINGLE_STEP
  form := .no_operands
  clocks := .fixed 50
  transfers := .fixed 5
  bytes := .notApplicable
  flags := ⟨.blank, .blank, .clear, .clear, .blank, .blank, .blank, .blank, .blank⟩
  pdfPage := 89
  pageSHA := "9fab4e3c5b2d24ea38662ddaab85e1956887d695518594702693c9c2b3fc7b33" }

/-- T221-P83-LOCK-1; exact raw page SHA below. -/
def expectedprefixLOCK : ExpectedSource := {
  family := .LOCK
  form := .no_operands
  clocks := .fixed 2
  transfers := .blank
  bytes := .fixed 1
  flags := ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩
  pdfPage := 83
  pageSHA := "6aff1be573c228bfe561648d3a5b15b46c310463e23aed44f95ff630089dcb15" }

/-- T221-P86-REP-1; exact raw page SHA below. -/
def expectedprefixREP : ExpectedSource := {
  family := .REP
  form := .no_operands
  clocks := .fixed 2
  transfers := .blank
  bytes := .fixed 1
  flags := ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩
  pdfPage := 86
  pageSHA := "f0e03b0e291191dd3f84706229d75b9e2f57184915841f8bf2fd01da240afeb6" }

/-- T221-P87-REPNE_REPNZ-1; exact raw page SHA below. -/
def expectedprefixREPNE : ExpectedSource := {
  family := .REPNE_REPNZ
  form := .no_operands
  clocks := .fixed 2
  transfers := .blank
  bytes := .fixed 1
  flags := ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩
  pdfPage := 87
  pageSHA := "537f31c28415dffb091fbc80a2ea94a331a84861f4c496e3860fdb44f6549d62" }

/-- T221-P88-SEGMENT-1; exact raw page SHA below. -/
def expectedprefixSEGMENT : ExpectedSource := {
  family := .SEGMENT
  form := .no_operands
  clocks := .fixed 2
  transfers := .blank
  bytes := .fixed 1
  flags := ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩
  pdfPage := 88
  pageSHA := "36190760c138f07773aceab7bbcc4621341ac8ce9c30f679653004854b4c070e" }

/-- T221-P80-JC-1; exact raw page SHA below. -/
def expectedaliasJC : ExpectedSource := {
  family := .JC
  form := .short_label
  clocks := .conditional 16 4
  transfers := .blank
  bytes := .fixed 2
  flags := ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩
  pdfPage := 80
  pageSHA := "26bdeef11205d91e7abed110b2f7742606f5aa0ab329c5744b80a820b3798182" }

/-- T221-P81-JNC-1; exact raw page SHA below. -/
def expectedaliasJNC : ExpectedSource := {
  family := .JNC
  form := .short_label
  clocks := .conditional 16 4
  transfers := .blank
  bytes := .fixed 2
  flags := ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩
  pdfPage := 81
  pageSHA := "ab54aa3fdf9c0058b00674a9d66d8594dd975639c114cf6e467861d88cab30af" }

/-- T221-P84-MOVSB_MOVSW-1; exact raw page SHA below. -/
def expectedaliasMOVSB : ExpectedSource := {
  family := .MOVSB_MOVSW
  form := .string
  clocks := .fixed 18
  transfers := .fixed 2
  bytes := .fixed 1
  flags := ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩
  pdfPage := 84
  pageSHA := "8e3f0dd83c52c65c86655f95dbb86bb9bf051d4d81d949888a1bf990a3e076a7" }

/-- T221-P84-MOVSB_MOVSW-2; exact raw page SHA below. -/
def expectedaliasRepeatMOVSW : ExpectedSource := {
  family := .MOVSB_MOVSW
  form := .repeat_string
  clocks := .repeat 9 17
  transfers := .perIteration 2
  bytes := .fixed 1
  flags := ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩
  pdfPage := 84
  pageSHA := "8e3f0dd83c52c65c86655f95dbb86bb9bf051d4d81d949888a1bf990a3e076a7" }

/-- T221-P87-REPE_REPZ-1; exact raw page SHA below. -/
def expectedaliasREPE : ExpectedSource := {
  family := .REPE_REPZ
  form := .no_operands
  clocks := .fixed 2
  transfers := .blank
  bytes := .fixed 1
  flags := ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩
  pdfPage := 87
  pageSHA := "537f31c28415dffb091fbc80a2ea94a331a84861f4c496e3860fdb44f6549d62" }

def remaining12Checks : List (String × Bool) := [
  ("externalINTR", checkExternal expectedexternalINTR (.maskable 67)),
  ("externalNMI", checkExternal expectedexternalNMI (.nonMaskable)),
  ("externalSingleStep", checkExternal expectedexternalSingleStep (.singleStep)),
  ("prefixLOCK", checkPrefix expectedprefixLOCK (.lock)),
  ("prefixREP", checkPrefix expectedprefixREP (.repeat .f3)),
  ("prefixREPNE", checkPrefix expectedprefixREPNE (.repeat .f2)),
  ("prefixSEGMENT", checkPrefix expectedprefixSEGMENT (.segment .ss)),
  ("aliasJC", checkAlias expectedaliasJC .JB [114, 0]),
  ("aliasJNC", checkAlias expectedaliasJNC .JAE [115, 0]),
  ("aliasMOVSB", checkAlias expectedaliasMOVSB .MOVS [164]),
  ("aliasRepeatMOVSW", checkAlias expectedaliasRepeatMOVSW .MOVS [243, 165]),
  ("aliasREPE", checkPrefixAlias expectedaliasREPE .REP (.repeat .f3))
]

def remaining12Failures : List String :=
  (remaining12Checks.filter (fun item => !item.2)).map Prod.fst

end SectorLisp.Intel8086.TimingRows.Remaining12Audit

#eval (SectorLisp.Intel8086.TimingRows.Remaining12Audit.remaining12Checks.length,
  SectorLisp.Intel8086.TimingRows.Remaining12Audit.remaining12Failures)
