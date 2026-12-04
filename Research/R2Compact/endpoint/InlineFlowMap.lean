import FlowReturns
import Complete
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs StreamAccum PrefixOwner PointerRoute
namespace InlineFlowMap
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
def pos (text : String) (col : Nat) : SurfPos := ⟨text.toList,col⟩
def lastPart := ": d\n? t\n: u\n"
def sibling := "  ? b\n" ++ lastPart
def afterColon := " -\n" ++ sibling
def sample := "---\n?\n  ? f\n  :\n    ? {}\n    :" ++ afterColon
def start := pos sample 0
def middleTail := "    :" ++ afterColon
def innerMap := "    ? {}\n" ++ middleTail
def outerTail := "  :\n" ++ innerMap
def middleMap := "  ? f\n" ++ outerTail
def rootSlot := pos ("\n" ++ middleMap) 1
def marker := pos ("\n?\n" ++ middleMap) 3
def mq := pos ("? f\n" ++ outerTail) 2
def iq := pos ("? {}\n" ++ middleTail) 4
def value4 := pos afterColon 5
def dslot := pos ("\n" ++ sibling) 7
def qslot := pos (" b\n" ++ lastPart) 3

theorem newline (s : String) (k : Nat) : SSLComments (pos ("\n" ++ s) k) (pos s 0) := by
  simp only [pos, String.toList_append]
  exact .withComment _ _ _ (.noSep _ _ (.break _ _ (.lf _ _))) (.nil _)
theorem two (s : String) : SIndent 2 (pos ("  " ++ s) 0) (pos s 2) := by
  simp only [pos, String.toList_append]
  exact .succ _ _ _ _ (.succ _ _ _ _ (.zero _))
def rootSeed : QuestionSeed start rootSlot 0 :=
  let origin : MarkerOrigin start marker := .explicit (.single _ _ _ _ (.nil _) (.none _) (.nil _)) (.mk _)
  questionFromMarker (some ⟨origin⟩) (newline ("?\n" ++ middleMap) 3) (.zero _) (.mk _ _)

theorem indent4 (s : String) : SIndent 4 (pos ("    " ++ s) 0) (pos s 4) := by
  simp only [pos, String.toList_append]
  exact .succ _ _ _ _ (.succ _ _ _ _ (.succ _ _ _ _ (.succ _ _ _ _ (.zero _))))
theorem indent6 (s : String) : SIndent 6 (pos ("      " ++ s) 0) (pos s 6) := by
  simp only [pos, String.toList_append]
  exact .succ _ _ _ _ (.succ _ _ _ _ (.succ _ _ _ _ (.succ _ _ _ _ (.succ _ _ _ _ (.succ _ _ _ _ (.zero _))))))
theorem newlineSafe : GNot SNsChar dslot := by
  intro e h
  cases h with
  | mk _ _ _ h => exact (by unfold isNsChar; decide : ¬isNsChar '\n') h

def fslot := pos (" f\n" ++ outerTail) 3
def gslot := pos (" {}\n" ++ middleTail) 5
def fEnd := pos ("\n" ++ outerTail) 5
def gEnd := pos ("\n" ++ middleTail) 10
def value2 := pos ("\n" ++ innerMap) 3

theorem scalarKey (ch : Char) (rest : List Char) (n c : Nat)
    (ns : isNsPlainSafe .flowOut ch) (ni : ¬ L4YAML.CharPredicates.isIndicatorProp ch) :
    ∀ e, SSLComments ⟨rest,c+2⟩ e → SBlockIndented n .blockOut ⟨' '::ch::rest,c⟩ e := by
  intro e ws
  exact .node _ _ _ _ (.flowInBlock _ _ _ _ _ _
    (.inline _ _ _ (.whites _ _ (.mk _ _ _ (.space _ _) (.nil _))))
    (.content _ _ _ _ (.plain _ _ _ _ (.mk _ _ _ _ _ (.mk _ _ _ _
      (.nonIndicator _ _ _ _ ns ni) (.nil _)) (.nil _)))) ws)

theorem fKey : ∀ e, SSLComments fEnd e → SBlockIndented 2 .blockOut fslot e :=
  scalarKey _ _ _ _ (ScalarProduction.not_blank_to_nsChar (by decide) (by decide) (by decide)) (by decide)
def fSeed : QuestionSeed start fslot 2 :=
  questionFromLanding (parkQuestion rootSeed) (newline middleMap 1) (two ("? f\n" ++ outerTail)) (.mk _ _)
def fHeld : KeyReturns start fslot 2 :=
  KeyReturns.fromQuestion fSeed (.mk _ _ : GLit '?' mq fslot)
def fValue : ValueReturns start value2 2 :=
  KeyReturns.complete fHeld fKey (newline outerTail 5) (two (":\n" ++ innerMap)) (.mk _ _)

def br := pos ("{}\n" ++ middleTail) 6
def afterClose := pos ("\n" ++ middleTail) 8
def content : SFlowContent 5 .flowOut br afterClose :=
  .flowMap _ _ _ _ (.empty _ _ _ _ _ _ (.mk _ _) (.none _) (.mk _ _))
def fill : ∀ e, SFlowContent 5 .flowOut br e → ∀ m, SSLComments e m → SBlockIndented 4 .blockOut gslot m :=
  fun _ c _ ws => .node _ _ _ _ (.flowInBlock _ _ _ _ _ _
    (.inline _ _ _ (.whites _ _ (.mk _ _ _ (.space _ _) (.nil _)))) (.content _ _ _ _ c) ws)
def held : KeyReturns start gslot 4 :=
  (KeyReturns.fromQuestion none (.mk _ _ : GLit '?' iq gslot)).append
    (KeyReturns.inValueForColon ((ReturnColumns.atWidth 2 [] (fun _ h => (List.not_mem_nil h).elim) : ValueReturns start value2 2).append fValue)
      (newline innerMap 3) (indent4 ("? {}\n" ++ middleTail)) (.mk _ _))
def received : ValueReturns start value4 4 :=
  FlowKeyFinish.fromKey held fill afterClose content (newline middleTail 8) (indent4 (":" ++ afterColon)) (.mk _ _)
theorem fullAndErased :
    0 ∈ received.cols 4 ∧ 0 ∈ received.cols 2 ∧
    0 ∉ (FlowKeyFinish.empty (start := start) afterClose content (newline middleTail 8)
      (indent4 (":" ++ afterColon)) (.mk _ _)).cols 2 := by decide +kernel
def nextSibling := pos "? t\n: u\n" 0
private theorem plain (ch : Char) (rest : List Char) (n c : Nat)
    (ns : isNsPlainSafe .flowOut ch) (ni : ¬ L4YAML.CharPredicates.isIndicatorProp ch) :
    SBlockIndented n .blockOut ⟨' '::ch::'\n'::rest,c⟩ ⟨rest,0⟩ := by
  apply scalarKey ch ('\n'::rest) n c ns ni
  exact .withComment _ _ _ (.noSep _ _ (.break _ _ (.lf _ _))) (.nil _)


theorem throughEOF : SLYamlStream start (pos "" 0) := by
  have blank : SBlockIndented 6 .blockIn dslot (pos sibling 0) := .empty _ _ _ _ (newline sibling 7)
  let gap : SIndent 1 value4 (pos ("-\n" ++ sibling) 6) := .succ _ _ _ _ (.zero _)
  let mark : GLit '-' (pos ("-\n" ++ sibling) 6) dslot := .mk _ _
  let bank := received.atCompactDash gap mark newlineSafe
  have saved : 0 ∈ bank.cols 2 := fullAndErased.2.1
  have b : SBlockIndented 2 .blockOut qslot (pos lastPart 0) :=
    plain _ _ _ _ (ScalarProduction.not_blank_to_nsChar (by decide) (by decide) (by decide)) (by decide)
  let siblingEntry : SBlockMapEntry 2 (pos ("? b\n" ++ lastPart) 2) (pos lastPart 0) := .explicitEmpty _ _ _ _ (.mk _ _) b
  have atRoot := bank.pay 2 0 saved _ blank _ (.nil _ _) _
    (.cons _ _ _ _ _ (two ("? b\n" ++ lastPart)) siblingEntry (.nil _ _))
  have d : SBlockIndented 0 .blockOut (pos " d\n? t\n: u\n" 1) nextSibling :=
    plain _ _ _ _ (ScalarProduction.not_blank_to_nsChar (by decide) (by decide) (by decide)) (by decide)
  have t : SBlockIndented 0 .blockOut (pos " t\n: u\n" 1) (pos ": u\n" 0) :=
    plain _ _ _ _ (ScalarProduction.not_blank_to_nsChar (by decide) (by decide) (by decide)) (by decide)
  have u : SBlockIndented 0 .blockOut (pos " u\n" 1) (pos "" 0) :=
    plain _ _ _ _ (ScalarProduction.not_blank_to_nsChar (by decide) (by decide) (by decide)) (by decide)
  have frame := atRoot _ _ (.zero _) (.mk _ _) _ d
  have ent : SBlockMapEntry 0 nextSibling (pos "" 0) := .explicit _ _ _ _ _ _ _ (.mk _ _) t (.zero _) (.mk _ _) u
  cases frame with
  | level _ _ _ _ go => exact (go _ (.cons _ _ _ _ _ (.zero _) ent (.nil _ _))).close

#print axioms throughEOF
theorem reachableSeparation :
    SLYamlStream start (pos "" 0) ∧
    SCompactMapTail 2 (pos sibling 0) (pos lastPart 0) ∧
    ExplValueLine start 0 (pos lastPart 0) ∧
    (¬ ∃ m, SSLComments dslot m ∧ SCompactSeqTail 6 m (pos lastPart 0)) ∧
    (¬ ∃ m, SBlockIndented 6 .blockIn dslot m ∧ SCompactSeqTail 6 m (pos lastPart 0)) := by
  have blank : SBlockIndented 6 .blockIn dslot (pos sibling 0) := .empty _ _ _ _ (newline sibling 7)
  let gap : SIndent 1 value4 (pos ("-\n" ++ sibling) 6) := .succ _ _ _ _ (.zero _)
  let mark : GLit '-' (pos ("-\n" ++ sibling) 6) dslot := .mk _ _
  let bank := received.atCompactDash gap mark newlineSafe
  have saved : 0 ∈ bank.cols 2 := fullAndErased.2.1
  have b : SBlockIndented 2 .blockOut qslot (pos lastPart 0) :=
    plain _ _ _ _ (ScalarProduction.not_blank_to_nsChar (by decide) (by decide) (by decide)) (by decide)
  let siblingEntry : SBlockMapEntry 2 (pos ("? b\n" ++ lastPart) 2) (pos lastPart 0) := .explicitEmpty _ _ _ _ (.mk _ _) b
  have atRoot := bank.pay 2 0 saved _ blank _ (.nil _ _) _
    (.cons _ _ _ _ _ (two ("? b\n" ++ lastPart)) siblingEntry (.nil _ _))
  have different : pos lastPart 0 ≠ pos sibling 0 := by
    intro eq
    have heads := congrArg (fun p : SurfPos => p.chars.head?) eq
    change (some ':' : Option Char) = some ' ' at heads
    cases heads
  refine ⟨throughEOF, .cons _ _ _ _ _ (two ("? b\n" ++ lastPart)) siblingEntry (.nil _ _), atRoot, ?_, ?_⟩
  · rintro ⟨m, comments, tail⟩
    exact R2Domain.noItemCompletion (rest := (" b\n" ++ lastPart).toList) (col := 6) comments different tail
  · exact R2Bare.noBareCompletion (r := (" b\n" ++ lastPart).toList) (c := 6) (by decide) different

#print axioms reachableSeparation
end InlineFlowMap
