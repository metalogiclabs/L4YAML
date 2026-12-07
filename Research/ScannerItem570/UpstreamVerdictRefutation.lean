/- Independent replay of upstream NASA/JPL item571/#422, authored there.
   Exact upstream pin f052eccc206c0b116ee36aae97d3a9de59329bc1.
   The original P171 proof section is unchanged; its unrelated P169 IO helper
   is excluded. Production imports are byte-identical between that owner
   and qualified item570. This refutes IffGap.verdict as stated, not the
   separate existential scanner-trace closure target. -/
import L4YAML.Proofs.Serialization.TraceOf.Converse
import L4YAML.Parser.Composition
import Lean
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace P171
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.Converse
/-! **Priority 171 (item 571): the `verdict` field of `IffGap`, by statement first.**  Item 569's
NEXT: build the folded trace of one `P169 G1` input.  Built on `a⏎--- &x⏎- *x` (the first `G1`
input without its comment line, which the fold does not need): the marker line is a continuation
line of the plain scalar `a` (`[206]` is missing from `[207]`, item 542), and `- *x` is then a bare
document behind a bare document (`implicitContinue`).  The trace is `[useAlias "x"]`. -/

def inp : String := "a\n--- &x\n- *x"
def l3 : List Char := ['-', ' ', '*', 'x']
def l2 : List Char := ['-', '-', '-', ' ', '&', 'x', '\n'] ++ l3

private lemma ns (c : Char) (h : isNsChar c := by unfold isNsChar; decide) : isNsChar c := h
private lemma nsx : isNsAnchorChar 'x' := by unfold isNsAnchorChar isNsChar; decide

/-- The first document of the folded reading: the plain scalar `a --- &x`, the marker line read as
its continuation line (`[69]` at `n = 0`). -/
lemma foldedDoc1 : TBlockNode 0 .blockIn ⟨'a' :: '\n' :: l2, 0⟩ ⟨l3, 0⟩ [] :=
  .flowInBlock 0 .blockIn _ _ ⟨'\n' :: l3, 6⟩ _ []
    (.inline 0 _ _ (.startOfLine _))
    (.content 0 .flowOut _ _ [] (.plain 0 .flowOut _ _
      (SNsPlainMultiLine.mk 0 .flowOut _ ⟨'\n' :: l2, 1⟩ _
        (SNsPlainOneLine.mk .flowOut _ _ _
          (SNsPlainFirst.nonIndicator .flowOut 'a' _ 0 (ns 'a') (by unfold isIndicatorProp; decide)) (.nil _))
        (.cons _ ⟨'\n' :: l3, 6⟩ _
          (SSNsPlainNextLine.mk 0 .flowOut _ _ ⟨l2, 0⟩ ⟨l2, 0⟩ ⟨l2, 0⟩ ⟨l2.tail, 1⟩ _
            (.nil _) (SBBreak.lf _ 1) (.nil _)
            (SFlowLinePrefix.mk 0 _ _ _ (.zero _) (.none _))
            (SNsPlainChar.safe .flowOut '-' _ 0 (ns '-') (by decide) (by decide))
            (.cons _ ⟨l2.tail.tail, 2⟩ _
              (SNbNsPlainInLineEntry.mk .flowOut _ _ _ (.nil _)
                (SNsPlainChar.safe .flowOut '-' _ 1 (ns '-') (by decide) (by decide)))
              (.cons _ ⟨l2.tail.tail.tail, 3⟩ _
                (SNbNsPlainInLineEntry.mk .flowOut _ _ _ (.nil _)
                  (SNsPlainChar.safe .flowOut '-' _ 2 (ns '-') (by decide) (by decide)))
                (.cons _ ⟨'x' :: '\n' :: l3, 5⟩ _
                  (SNbNsPlainInLineEntry.mk .flowOut _ ⟨'&' :: 'x' :: '\n' :: l3, 4⟩ _
                    (.cons _ _ _ (SSWhite.space _ 3) (.nil _))
                    (SNsPlainChar.safe .flowOut '&' _ 4 (ns '&') (by decide) (by decide)))
                  (.cons _ ⟨'\n' :: l3, 6⟩ _
                    (SNbNsPlainInLineEntry.mk .flowOut _ _ _ (.nil _)
                      (SNsPlainChar.safe .flowOut 'x' _ 5 (ns 'x') (by decide) (by decide)))
                    (.nil _))))))
          (.nil _)))))
    (.withComment _ ⟨l3, 0⟩ _ (.noSep _ _ (.break _ _ (SBBreak.lf _ 6))) (.nil _))

/-- The second document of the folded reading: the sequence `- *x`, a bare document. -/
lemma foldedDoc2 : TBlockNode 0 .blockIn ⟨l3, 0⟩ ⟨[], 4⟩ [Event.useAlias "x"] :=
  TBlockNode.blockSeq 0 .blockIn 0 _ _ _ _ [] [Event.useAlias "x"] (.none _) (.startOfLine _ _ (.nil _))
    (.single 0 _ _ ⟨[' ', '*', 'x'], 1⟩ ⟨[' ', '*', 'x'], 1⟩ _ _ (.zero _) (GLit.mk _ 0)
      (fun _ hg => by cases hg with | mk _ _ _ hp => exact absurd hp (by unfold isNsChar; decide))
      (.node 0 .blockIn _ _ _
        (.flowInBlock 1 .blockIn _ ⟨['*', 'x'], 2⟩ ⟨[], 4⟩ _ _
          (.inline 1 _ _ (.whites _ _ (GPlus.mk _ _ _ (SSWhite.space _ 1) (.nil _))))
          (.alias 1 .flowOut _ _ _
            (And.intro
              (SCNsAliasNode.mk _ 2 ⟨[], 4⟩
                (GPlus.mk _ _ _ (GChar.mk 'x' _ 3 nsx) (.nil _))
                (fun _ hg => by cases hg))
              (by decide)))
          (.withComment _ _ _ (.noSep _ _ (.eof 4)) (.nil _)))))

/-- **The folded trace**: `a⏎--- &x⏎- *x` read as the bare documents `a --- &x` and `- *x`. -/
lemma traceOf_folded : TraceOf inp [Event.useAlias "x"] := by
  have h1 : TLYamlStream ⟨'a' :: '\n' :: l2, 0⟩ ⟨l3, 0⟩ [] := by
    simpa using TLYamlStream.single _ _ _ _ [] [] (.nil _)
      (.some _ _ _ (.bare _ _ _ (.mk _ _ _ foldedDoc1))) (.nil _)
  have := TLYamlStream.implicitContinue _ _ _ ⟨[], 4⟩ ⟨[], 4⟩ [] [Event.useAlias "x"] [] h1 (.nil _)
    (.some _ _ _ (.bare _ _ _ (.mk _ _ _ foldedDoc2))) (.nil _)
  have e : inp.toList = 'a' :: '\n' :: l2 := by decide
  exact ⟨4, by rw [e]; simpa using this⟩

lemma folded_illFormed : ¬ SerializationWellFormed [Event.useAlias "x"] := fun h => by
  have := (checkFrom_correct _ _).2 h
  revert this; decide

/-- The input has an ill-formed trace. -/
lemma not_traceWellFormed : ¬ TraceWellFormed inp := fun h => folded_illFormed (h _ traceOf_folded)

lemma parses : ∃ docs, parseYaml inp = .ok docs := by
  have h : (match parseYaml inp with | .ok _ => true | .error _ => false) = true := by native_decide
  cases hp : parseYaml inp with
  | error e => simp [hp] at h
  | ok d => exact ⟨d, rfl⟩

/-- **The biconditional of 7.7 is false at an accepted input.** -/
lemma iff_refuted :
    ¬ ((∃ docs, parseYaml inp = .ok docs) ↔ ExactSurfaceLanguage inp ∧ TraceWellFormed inp) :=
  fun h => not_traceWellFormed (h.1 parses).2

/-- **`IffGap` is uninhabited there**: `verdict` is the field that fails. -/
lemma not_iffGap : ¬ IffGap inp := fun g => iff_refuted (parse_iff_grammar_of_gap inp g)

lemma verdict_refuted : ¬ (∀ tokens ev, scan inp = .ok tokens → (∃ docs, parseYaml inp = .ok docs) →
    SerializationWellFormed (tokenEvents tokens) → TraceOf inp ev → SerializationWellFormed ev) :=
  fun h => by
    have hc : (match scan inp with | .ok ts => checkFrom {} (tokenEvents ts) | .error _ => false) = true := by
      native_decide
    cases hs : scan inp with
    | error e => simp [hs] at hc
    | ok ts =>
      rw [hs] at hc
      exact folded_illFormed (h ts _ hs parses ((checkFrom_correct _ _).1 hc) traceOf_folded)

end P171

run_cmd Lean.Elab.Command.liftCoreM do
  let standard := #[``propext,``Classical.choice,``Quot.sound]
  for root in #[``P171.iff_refuted,``P171.verdict_refuted] do
    let axioms ← Lean.collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in upstream refutation"
    let mut count : Nat := 0
    for name in axioms do
      unless standard.contains name do
        unless ← L4YAML.replayBooleanAxiom name do
          throwError "Upstream refutation claim did not independently replay: {name}"
        count := count+1
    Lean.logInfo m!"Upstream item571 statement refutation independently PASS: {root}; raw={axioms.size}; nonstandard replay={count}/{count}"
