import GrammarRenewalBodyRun
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerLicense
open L4YAML.Tests.Guards.GrammarBlockOwnerNative L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarBlockCustody
open L4YAML.Tests.Guards.GrammarAtomicPlan L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.GrammarDocumentWindow L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)
open L4YAML.Tests.Guards.GrammarRenewalSchedule
namespace L4YAML.Tests.Guards.GrammarDirectiveStreamPlan

/-- The stream retains the original document readiness flag. A body can
    start only at the fresh native root; after a completed body a real
    document separator must reset that root before another bare body. -/
inductive DStreamPlan : Bool → Bool → SurfPos → SurfPos → Prop where
  | nil {ready allow q} : DStreamPlan ready allow q q
  | trivia {ready allow q r f} : r.chars <:+ q.chars → skipSep q=skipSep r → DStreamPlan ready allow r f → DStreamPlan ready allow q f
  | directive {ready q r f} : SLDirective q r → DStreamPlan false true r f → DStreamPlan ready true q f
  | start {ready allow q r f} : SCDirectivesEnd q r → r.chars.head?.all isBlankBool=true → DStreamPlan true false r f → DStreamPlan ready allow q f
  | finish {ready allow q r f} : SCDocumentEnd q r → r.chars.head?.all isBlankBool=true → DStreamPlan true true r f → DStreamPlan ready allow q f
  | body {allow q r f ev} : TLBareDocument q r ev → Completed (RootEnv q) none q r → DStreamPlan false false r f → DStreamPlan true allow q f
  | forget {allow q f} : DStreamPlan false allow q f → DStreamPlan true allow q f

lemma weaken_ready {ready allow : Bool} {q f : SurfPos} (h : DStreamPlan false allow q f) :
    DStreamPlan ready allow q f := by
  cases ready
  · exact h
  · exact .forget h

lemma add_directives_tail {ready : Bool} {q r f : SurfPos} {ev : List Event}
    (h : TStar TLOtherDirective q r ev) (ht : DStreamPlan false true r f) : DStreamPlan ready true q f := by
  induction h generalizing ready with
  | nil => exact weaken_ready ht
  | cons _ _ _ _ _ hd _ ih => exact .directive hd.1.1 (ih ht)

lemma add_directives {ready : Bool} {q r f : SurfPos} {ev : List Event}
    (h : TLDirectiveRun q r ev) (ht : DStreamPlan false true r f) : DStreamPlan ready true q f := by
  cases h with
  | plain _ _ _ hp =>
    cases hp with | mk _ _ _ _ _ hd hr => exact .directive hd.1.1 (add_directives_tail hr ht)
  | yaml _ _ _ _ _ _ _ h1 h2 h3 =>
    exact add_directives_tail h1 (.directive h2.1.1 (add_directives_tail h3 ht))

lemma add_explicit_body {q r f : SurfPos} {ev : List Event} (h : TLExplicitBody q r ev)
    (hf : DocFollow (skipSep r)) (ht : DStreamPlan false false r f) : DStreamPlan true false q f := by
  rcases body_cases h with hb|⟨hc,_⟩
  · exact .body hb (original_document_schedule hb hf) ht
  · exact .trivia (sslComments_suffix hc) (sslComments_skip hc) (.forget ht)

lemma add_explicit_doc {ready allow : Bool} {q r f : SurfPos} {ev : List Event}
    (h : TLExplicitDocument q r ev) (hf : DocFollow (skipSep r))
    (ht : DStreamPlan false false r f) : DStreamPlan ready allow q f := by
  cases h with
  | withContent _ m _ _ hm hb =>
    have hcol : m.col≠0 := by cases hm; simp
    exact .start hm (explicit_blank hb hcol) (add_explicit_body hb hf ht)

lemma add_any_doc {q r f : SurfPos} {ev : List Event} (h : TLAnyDocument q r ev)
    (hf : DocFollow (skipSep r)) (ht : DStreamPlan false false r f) : DStreamPlan true true q f := by
  cases h with
  | bare _ _ _ hb => exact .body hb (original_document_schedule hb hf) ht
  | explicit _ _ _ he => exact add_explicit_doc he hf ht
  | directive _ _ _ hd =>
    cases hd with
    | mk _ _ s₂ _ _ _ hr hm hb =>
      have hcol : s₂.col≠0 := by cases hm; simp
      exact add_directives hr (.start hm (explicit_blank hb hcol) (add_explicit_body hb hf ht))

lemma add_suffix {ready allow : Bool} {q r f : SurfPos} {ev : List Event}
    (h : TLDocumentSuffix q r ev) (ht : DStreamPlan true true r f) : DStreamPlan ready allow q f := by
  cases h with
  | mk _ m _ hm hc =>
    have hcol : m.col≠0 := by cases hm; simp
    exact .finish hm (comments_blank hc hcol) (.trivia (sslComments_suffix hc) (sslComments_skip hc) ht)

lemma chain_stream {ready : Bool} {q r : SurfPos} {ev : List Event} (h : Chain ready q r ev)
    (hf : r.chars=[]) : DStreamPlan ready ready q r := by
  induction h with
  | nil => exact .nil
  | skip _ _ _ _ _ hc _ ih => exact .trivia (slComment_suffix hc) (slComment_skip hc) (ih hf)
  | suffix _ _ _ _ _ _ hs _ ih => exact add_suffix hs (ih hf)
  | explicit _ _ _ _ _ _ hx ht ih => exact add_explicit_doc hx (chain_follow ht rfl hf) (ih hf)
  | doc _ _ _ _ _ hd ht ih => exact add_any_doc hd (chain_follow ht rfl hf) (ih hf)

lemma prepend_comments {ready allow : Bool} {q r f : SurfPos} (h : GStar SLComment q r)
    (ht : DStreamPlan ready allow r f) : DStreamPlan ready allow q f := by
  induction h with
  | nil => exact ht
  | cons _ _ _ hc _ ih => exact .trivia (slComment_suffix hc) (slComment_skip hc) (ih ht)

theorem original_directive_stream {i : String} {ev : List Event} (h : TraceOf i ev) :
    ∃ col, DStreamPlan true true (behindMark i.toList) ⟨[],col⟩ := by
  obtain ⟨col,ht⟩ := h
  obtain ⟨s₀,hpre,k⟩ := stream_chain ht
  have hch := k (.nil false _)
  have hm := L4YAML.Tests.Guards.OwedSeedClosure.seed_mark _ _ _ _ hpre hch rfl
  -- Chain begins with its real first document readiness.
  exact ⟨col,prepend_comments hm (chain_stream hch rfl)⟩

#print axioms original_directive_stream
end L4YAML.Tests.Guards.GrammarDirectiveStreamPlan
