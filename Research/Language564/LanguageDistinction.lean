import L4YAML.Proofs.Serialization.TraceOf.Converse
import L4YAML.Proofs.Serialization.TraceOf.Document
namespace LanguageDistinction
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed

-- Exact owner item564 witness, reused rather than rediscovered.
private lemma ns_a : isNsAnchorChar 'a' := by unfold isNsAnchorChar isNsChar; decide

abbrev w0 : SurfPos := ⟨['&', 'a', '\n', '*', 'a'], 0⟩
abbrev w2 : SurfPos := ⟨['\n', '*', 'a'], 2⟩
abbrev w3 : SurfPos := ⟨['*', 'a'], 0⟩
abbrev w5 : SurfPos := ⟨[], 2⟩

/-- `&a⏎*a` read as two bare documents through `implicitContinue`: `&a` on an empty node, then `*a`. -/
lemma readAnchorAlias : TLYamlStream w0 w5 [Event.defineAnchor "a", Event.useAlias "a"] :=
  .implicitContinue w0 w3 w3 w5 w5 [Event.defineAnchor "a"] [Event.useAlias "a"] []
    (.single w0 w0 w3 w3 [Event.defineAnchor "a"] [] (.nil _)
      (.some _ _ _ (.bare _ _ _ (.mk _ _ _
        (.flowInBlock 0 .blockIn w0 w0 w2 w3 [Event.defineAnchor "a"]
          (.inline 0 _ _ (.startOfLine _))
          (.propsEmpty 0 .flowOut w0 w2 _
            (TCNsProperties.anchorFirst w0 w2 w2 [Event.defineAnchor "a"] []
              (And.intro
                (SCNsAnchorProperty.mk _ 0 w2
                  (GPlus.mk _ _ _ (GChar.mk 'a' _ 1 ns_a) (.nil _))
                  (fun _ hg => by
                    cases hg with
                    | mk _ _ _ hp => exact absurd hp (by unfold isNsAnchorChar isNsChar; decide)))
                (by decide))
              (.none _)))
          (.withComment w2 w3 w3 (.noSep _ _ (.break _ _ (SBBreak.lf _ 2))) (.nil _))))))
      (.nil _))
    (.nil _)
    (.some _ _ _ (.bare _ _ _ (.mk _ _ _
      (.flowInBlock 0 .blockIn w3 w3 w5 w5 [Event.useAlias "a"]
        (.inline 0 _ _ (.startOfLine _))
        (.alias 0 .flowOut w3 w5 _
          (And.intro
            (SCNsAliasNode.mk _ 0 w5
              (GPlus.mk _ _ _ (GChar.mk 'a' _ 1 ns_a) (.nil _))
              (fun _ hg => by cases hg))
            (by decide)))
        (.withComment _ _ _ (.noSep _ _ (.eof 2)) (.nil _))))))
    (.nil _)


lemma anchorAlias_trace : TraceOf "&a\n*a" [Event.defineAnchor "a", Event.useAlias "a"] :=
  ⟨2, readAnchorAlias⟩

theorem duplicateDeclaration_invisible (env : Env) (handle : String) (tail : List Event) :
    checkFrom env (.declareTag handle :: .declareTag handle :: tail) =
    checkFrom env (.declareTag handle :: tail) := by
  have h : EnvEquivalent
      { env with tagHandles := handle :: handle :: env.tagHandles }
      { env with tagHandles := handle :: env.tagHandles } := by
    simp [EnvEquivalent]
  exact checkFrom_envEquivalent h tail

theorem duplicateDeclaration_wf_iff (env : Env) (handle : String) (tail : List Event) :
    WellFormedFrom env (.declareTag handle :: .declareTag handle :: tail) ↔
    WellFormedFrom env (.declareTag handle :: tail) := by
  rw [← checkFrom_correct, ← checkFrom_correct, duplicateDeclaration_invisible]

theorem aliasWithoutBoundary (name : String) :
    checkFrom {} [.defineAnchor name, .useAlias name] = true := by
  simp [checkFrom, AliasAllowed]

theorem aliasWithBoundary (name : String) :
    checkFrom {} [.defineAnchor name, .beginDocument, .useAlias name] = false := by
  simp [checkFrom, AliasAllowed, Env.reset]

theorem anchorAlias_witness_wf :
    SerializationWellFormed [.defineAnchor "a", .useAlias "a"] :=
  (serializationWellFormed_iff_check _).2 (aliasWithoutBoundary "a")

private def tagLineChars (r : List Char) : List Char :=
  '%' :: 'T' :: 'A' :: 'G' :: ' ' :: '!' :: '!' :: ' ' :: 't' :: ':' :: '\n' :: r

private lemma lineGrammar (r : List Char) :
    SLDirective ⟨tagLineChars r, 0⟩ ⟨r, 0⟩ := by
  unfold tagLineChars
  refine SLDirective.tag _ 0
    ⟨'!' :: '!' :: ' ' :: 't' :: ':' :: '\n' :: r, 5⟩
    ⟨' ' :: 't' :: ':' :: '\n' :: r, 7⟩
    ⟨'t' :: ':' :: '\n' :: r, 8⟩
    ⟨'\n' :: r, 10⟩
    ⟨r, 0⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ h
    cases h with
    | mk _ _ _ hp => exact (by unfold isNsChar; decide : ¬ isNsChar ' ') hp
  · exact .cons _ _ _ (.space _ 4) (.nil _)
  · exact .cons _ _ _ (GChar.mk '!' _ 5 (Or.inr rfl))
      (.cons _ _ _ (GChar.mk '!' _ 6 (Or.inr rfl)) (.nil _))
  · intro _ h
    cases h with
    | mk _ _ _ hp => exact (by decide : ¬ (isWordCharProp ' ' ∨ ' ' = '!')) hp
  · exact .cons _ _ _ (.space _ 7) (.nil _)
  · exact .cons _ _ _ (GChar.mk 't' _ 8 (by decide))
      (.cons _ _ _ (GChar.mk ':' _ 9 (by decide)) (.nil _))
  · exact .withComment _ _ _ (.noSep _ _ (.break _ _ (.lf _ 10))) (.nil _)
  · exact ⟨['t', ':'], rfl, by decide⟩

private def d0 : SurfPos := ⟨tagLineChars (tagLineChars ['-', '-', '-', ' ', 'a']), 0⟩
private def d1 : SurfPos := ⟨tagLineChars ['-', '-', '-', ' ', 'a'], 0⟩
private def d2 : SurfPos := ⟨['-', '-', '-', ' ', 'a'], 0⟩
private def d3 : SurfPos := ⟨[' ', 'a'], 3⟩
private def d4 : SurfPos := ⟨['a'], 4⟩
private def d5 : SurfPos := ⟨[], 5⟩

private lemma firstDirective : TLDirective d0 d1 [] :=
  ⟨lineGrammar _, by decide⟩
private lemma secondDirective : TLDirective d1 d2 [] :=
  ⟨lineGrammar _, by decide⟩

private lemma plainBody : TLExplicitBody d3 d5 [] := by
  refine .left _ _ _ (.mk _ _ _ (.flowInBlock 0 .blockIn d3 d4 d5 d5 []
    (.inline 0 _ _ (.whites _ _ (.mk _ _ _ (.space _ 3) (.nil _)))) ?_ ?_))
  · exact .content 0 .flowOut _ _ [] (.plain 0 .flowOut _ _
      (SNsPlainMultiLine.mk 0 .flowOut _ _ _
        (SNsPlainOneLine.mk .flowOut _ _ _
          (SNsPlainFirst.nonIndicator .flowOut 'a' _ 4
            (by unfold isNsPlainSafe isNsChar; decide) (by decide)) (.nil _)) (.nil _)))
  · exact .withComment _ _ _ (.noSep _ _ (.eof 5)) (.nil _)

theorem duplicateTag_trace :
    TraceOf "%TAG !! t:\n%TAG !! t:\n--- a"
      [.beginDocument] := by
  have dirs : TPlus TLDirective d0 d2 [] :=
    .mk _ _ _ [] [] firstDirective
      (.cons _ _ _ [] [] secondDirective (.nil _))
  have doc : TLDirectiveDocument d0 d5 [.beginDocument] :=
    .mk _ d2 d3 _ [] []
      dirs (.mk [' ', 'a']) plainBody
  exact ⟨5, .single d0 d0 d5 d5 [.beginDocument] []
    (.nil _) (.some _ _ _ (.directive _ _ _ doc)) (.nil _)⟩

theorem duplicateTag_witness_wf :
    SerializationWellFormed [.beginDocument] := by
  exact (serializationWellFormed_iff_check _).2 rfl


private def namedLineChars (r : List Char) : List Char :=
  '%' :: 'T' :: 'A' :: 'G' :: ' ' :: '!' :: 'e' :: '!' :: ' ' :: 't' :: ':' :: '\n' :: r

private lemma namedLineGrammar (r : List Char) :
    SLDirective ⟨namedLineChars r, 0⟩ ⟨r, 0⟩ := by
  unfold namedLineChars
  refine SLDirective.tag _ 0
    ⟨'!' :: 'e' :: '!' :: ' ' :: 't' :: ':' :: '\n' :: r, 5⟩
    ⟨' ' :: 't' :: ':' :: '\n' :: r, 8⟩
    ⟨'t' :: ':' :: '\n' :: r, 9⟩
    ⟨'\n' :: r, 11⟩
    ⟨r, 0⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ h
    cases h with
    | mk _ _ _ hp => exact (by unfold isNsChar; decide : ¬ isNsChar ' ') hp
  · exact .cons _ _ _ (.space _ 4) (.nil _)
  · exact .cons _ _ _ (GChar.mk '!' _ 5 (Or.inr rfl))
      (.cons _ _ _ (GChar.mk 'e' _ 6 (Or.inl (by decide)))
        (.cons _ _ _ (GChar.mk '!' _ 7 (Or.inr rfl)) (.nil _)))
  · intro _ h
    cases h with
    | mk _ _ _ hp => exact (by decide : ¬ (isWordCharProp ' ' ∨ ' ' = '!')) hp
  · exact .cons _ _ _ (.space _ 8) (.nil _)
  · exact .cons _ _ _ (GChar.mk 't' _ 9 (by decide))
      (.cons _ _ _ (GChar.mk ':' _ 10 (by decide)) (.nil _))
  · exact .withComment _ _ _ (.noSep _ _ (.break _ _ (.lf _ 11))) (.nil _)
  · exact ⟨['t', ':'], rfl, by decide⟩


private def nd0 : SurfPos := ⟨namedLineChars (namedLineChars ['-', '-', '-', ' ', 'a']), 0⟩
private def nd1 : SurfPos := ⟨namedLineChars ['-', '-', '-', ' ', 'a'], 0⟩
private lemma namedFirst : TLDirective nd0 nd1 [.declareTag "!e!"] :=
  ⟨namedLineGrammar _, by decide⟩
private lemma namedSecond : TLDirective nd1 d2 [.declareTag "!e!"] :=
  ⟨namedLineGrammar _, by decide⟩

theorem duplicateNamedTag_trace :
    TraceOf "%TAG !e! t:\n%TAG !e! t:\n--- a"
      [.beginDocument, .declareTag "!e!", .declareTag "!e!"] := by
  have dirs : TPlus TLDirective nd0 d2 [.declareTag "!e!", .declareTag "!e!"] :=
    .mk _ _ _ [.declareTag "!e!"] [.declareTag "!e!"] namedFirst
      (.cons _ _ _ [.declareTag "!e!"] [] namedSecond (.nil _))
  have doc : TLDirectiveDocument nd0 d5 [.beginDocument, .declareTag "!e!", .declareTag "!e!"] :=
    .mk _ d2 d3 _ [.declareTag "!e!", .declareTag "!e!"] []
      dirs (.mk [' ', 'a']) plainBody
  exact ⟨5, .single nd0 nd0 d5 d5 [.beginDocument, .declareTag "!e!", .declareTag "!e!"] []
    (.nil _) (.some _ _ _ (.directive _ _ _ doc)) (.nil _)⟩

theorem duplicateNamedTag_witness_wf :
    SerializationWellFormed [.beginDocument, .declareTag "!e!", .declareTag "!e!"] :=
  (serializationWellFormed_iff_check _).2 rfl

-- Explicitly pin the source event projection, not the parser verdict.
theorem builtinDeclaration_projection :
    L4YAML.Proofs.Serialization.EventsOf.declaredHandle "%TAG !! t:\n".toList = none := by decide
theorem namedDeclaration_projection :
    L4YAML.Proofs.Serialization.EventsOf.declaredHandle "%TAG !e! t:\n".toList = some "!e!" := by decide

#print axioms duplicateNamedTag_trace
#print axioms duplicateNamedTag_witness_wf
#print axioms builtinDeclaration_projection
#print axioms namedDeclaration_projection
#print axioms anchorAlias_trace
#print axioms anchorAlias_witness_wf
#print axioms duplicateDeclaration_invisible
#print axioms duplicateDeclaration_wf_iff
#print axioms aliasWithoutBoundary
#print axioms aliasWithBoundary
#print axioms duplicateTag_trace
#print axioms duplicateTag_witness_wf
end LanguageDistinction
