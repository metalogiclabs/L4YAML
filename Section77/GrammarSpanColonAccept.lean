import GrammarSpanFlowAccept
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.FlowSync
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Need OrdinaryColonFollow)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarRoleIndicators
open L4YAML.Tests.Guards.GrammarFlowCommon
open L4YAML.Tests.Guards.GrammarFlowDirective
open L4YAML.Tests.Guards.GrammarLiveFlowKey
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (Fragment)
open L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.GrammarNativePhaseStack
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (SourceColonFollower colon_fragment adOf_flow_prep colon_adjacency colon_dispatch_value)
open L4YAML.Tests.Guards.GrammarKeySpanTape
open L4YAML.Tests.Guards.GrammarKeySpanCut (SpanNote KeySpanCut)
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarSpanColonAccept

/-- A colon found in an original implicit sequence pair carries its
exact key start, end, span order and one-line proof. Other flow colons
(maps, explicit or empty keys) do not require this note. -/
def NoteAt (note : Option SpanNote) (landing : SurfPos) : Prop :=
  ∀ n, note = some n → n.Valid ∧ n.colon = landing

lemma NoteAt.none (landing : SurfPos) : NoteAt none landing := by
  intro _ hn; cases hn

theorem tape_seek_colon {s f landing : SurfPos} {a b ps rs : List Bool} {u v : Role}
    (h : Tape s f a b u v ps rs) (hf : a ≠ [])
    (hq : skipSep s = landing) (hc : landing.chars.head? = some ':')
    (hselect : SourceColonFollower landing ∨ u = .json) :
    (a=b ∧ ps=rs ∧ RoleRel a u v ∧ skipSep f=landing) ∨
    ∃ r tail, ∃ note : Option SpanNote,
      ps=false::tail ∧ GLit ':' landing r ∧ (OrdinaryColonFollow r.chars ∨ u=.json) ∧
      Tape r f a b .mid v (true::tail) rs ∧ NoteAt note landing := by
  induction h with
  | nil => exact .inl ⟨rfl,rfl,Or.inr rfl,hq⟩
  | atom h =>
    rcases L4YAML.Tests.Guards.GrammarEntryPhaseCut.fragment_next h with ⟨hab,hps,hr,he⟩ | ⟨hskip,_⟩
    · exact .inl ⟨hab,hps,hr,he.symm.trans hq⟩
    · rw [hskip] at hq
      subst landing
      rcases colon_fragment h hf hc hselect hskip with ⟨tail,he1,he2,rfl,rfl,hl,ho⟩ | ⟨rfl,rfl,rfl,he⟩
      · exact .inr ⟨_,tail,none,he1,hl,ho,he2 ▸ Tape.nil,NoteAt.none _⟩
      · exact .inl ⟨rfl,rfl,RoleRel.rfl' _ _,he.symm.trans hskip⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hf hq hselect with ⟨rfl,rfl,hrole,hskip⟩ | ⟨r,tail,note,hps,hfcol,hfol,ht,hnote⟩
    · have hrole' := hrole.resolve_left hf
      rcases ih2 hf hskip (by rwa [←hrole']) with ⟨rfl,rfl,hrel',hf'⟩ | ⟨r,tail,note,hps,hfcol,hfol,ht,hnote⟩
      · exact .inl ⟨rfl,rfl,hrole.trans hrel',hf'⟩
      · exact .inr ⟨r,tail,note,hps,hfcol,by rwa [hrole'],ht,hnote⟩
    · exact .inr ⟨r,tail,note,hps,hfcol,hfol,.append ht hr,hnote⟩
  | @keySpan origin s k f a b u v w ps qs rs started hstart hhead hspan hline hcol hl hr ih1 ih2 =>
    rcases ih1 hf hq hselect with ⟨rfl,rfl,hrole,hskip⟩ | ⟨r,tail,note,hps,hfcol,hfol,ht,hnote⟩
    · have hrole' := hrole.resolve_left hf
      have he : skipSep k = k := by cases hcol; simp [skipSep,skip]
      have hland : k = landing := he.symm.trans hskip
      rcases ih2 hf hskip (by rwa [←hrole']) with ⟨_,heq,hrel',hf'⟩ | ⟨r,tail,note,hps,hfcol,hfol,ht,_⟩
      · exact .inl ⟨rfl,heq,hrole.trans hrel',hf'⟩
      · refine .inr ⟨r,tail,some ⟨a.length,origin,k,started⟩,hps,hfcol,by rwa [hrole'],ht,?_⟩
        intro n hn; cases hn; exact ⟨⟨hspan,hline⟩,hland⟩
    · exact .inr ⟨r,tail,note,hps,hfcol,hfol,.keySpan true (by simp) hhead hspan hline hcol ht hr,hnote⟩

def LineGuard (s : ScannerState) : Prop :=
  s.simpleKey.possible = true → s.isInFlowSequence = true →
    s.explicitKeyLine = none → s.simpleKey.pos.line = s.line ∧ s.col ≤ s.simpleKey.pos.col + 1024

/-- Only an origin alignment is needed if the grammar supplied an implicit
sequence span. Empty/explicit keys and maps have their own line gate. -/
def LineReceipt (p : ScannerState) (note : Option SpanNote) : Prop :=
  match note with
  | none => LineGuard p
  | some n => p.simpleKey.pos.col = n.origin.col ∧ KeyAt p.input p.simpleKey n.origin

lemma line_of_receipt {p : ScannerState} {n : Option SpanNote} {landing : SurfPos}
    (hc : ScannerSurfCorr p landing) (h : NoteAt n landing)
    (hreceipt : LineReceipt p n) : LineGuard p := by
  cases n with
  | none => exact hreceipt
  | some n =>
    obtain ⟨hv,he⟩ := h n rfl
    rw [←he] at hc
    intro _ _ _
    exact L4YAML.Tests.Guards.GrammarKeySpanCut.note_line hv hreceipt hc

theorem plan_span_colon {i : String} {s p : ScannerState}
    (path : ScanPrefix i s) (ht : KeySpanCut i s) (hf : s.inFlow = true)
    (hp : scanNextToken_preprocess s = .ok (some (p,':')))
    (hselect : (p.peekAt? 1).all (fun c => isBlankBool c || isFlowIndicatorBool c) = true ∨ nativeRole s = .json)
    (hfloor : ¬ (p.currentIndent ≥ 0 ∧ (p.col : Int) ≤ p.currentIndent))
    : ∃ landing note, ScannerSurfCorr p landing ∧ NoteAt note landing ∧
      (LineReceipt p note → ∃ t, Recipe s (some t) ∧ KeySpanCut i t) := by
  obtain ⟨q,col,u,v,ps,hq,hrole,hTape,hphase,hreal⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p ':' hp
  have hhead := (peek_eq_head_of_corr hcl).symm.trans hpk
  have hstop : skipSep landing = landing := by
    obtain ⟨chars,k⟩ := landing
    cases chars with
    | nil => cases hhead
    | cons x r => simp at hhead; subst x; simp [skipSep,skip]
  have hland : skipSep q = landing := by
    rw [hq,surf_of_corr (prefix_input path) hs,hskip,hstop]
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hnonempty : s.flowStack.toList.reverse ≠ [] := by
    have hh := L4YAML.Tests.Guards.GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hsync
    intro he
    simp [he,hf] at hh
  have hrole' := hrole.resolve_left hnonempty
  have hselect' : SourceColonFollower landing ∨ u = .json := by
    rcases hselect with he | he
    · exact .inl (by unfold SourceColonFollower; rwa [peekAt_of_corr hcl] at he)
    · exact .inr (hrole'.symm.trans he)
  rcases tape_seek_colon hTape hnonempty hland hhead hselect' with ⟨_,_,_,hempty⟩ | ⟨r,tail,note,hps,hpiece,hfol,hrest,hnote⟩
  · have hh := congrArg (fun a : SurfPos => a.chars.head?) hempty
    simp [skipSep,skip,hhead] at hh
  · subst ps
    have hmark : activeMark s = false := by
      have hh := hphase.active hf
      simpa using hh.symm
    have hpf : p.inFlow = true := by
      unfold ScannerState.inFlow at *
      rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]; exact hf
    have had := adOf_flow_prep path hf hp
    have hstack : agrees p s.flowStack.toList.reverse := by
      unfold agrees
      rw [L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp]
    have hfollow : OrdinaryColonFollow r.chars ∨ (LastTokenReal s.tokens ∧ nativeRole s = .json) := by
      rcases hfol with he | he
      · exact .inl he
      · exact .inr ⟨hreal hnonempty,hrole'.trans he⟩
    have hsel : isValueCandidate p = true := by
      rcases hfollow with he | ⟨hr,hj⟩
      · exact ordinary_colon_candidate hcl hpiece hpf he.1
      · have hh := prefix_glued path hf hr hj hp
        rwa [had] at hh
    refine ⟨landing,note,hcl,hnote,?_⟩
    intro hreceipt
    have hline := line_of_receipt hcl hnote hreceipt
    have hv := (prepared_value_iff_one_line path hf hp hcl hpiece hfollow (hreal hnonempty) hmark).mpr hline
    obtain ⟨t,hd,hcorr,hstk,hnrole,hrreal⟩ := colon_receipt hcl hpiece hpf hsel hv hstack
    have hdp : p.directivesPresent = false := by
      rw [L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
      exact prefix_flow_no_directives path hf
    have hmarker : p.col = 0 → atDocumentStart p = false ∧ atDocumentEnd p = false := by
      intro hz
      have hzero : p.peekAt? 0 = p.peek? := rfl
      simp [atDocumentStart,atDocumentEnd,hzero,hpk]
    have hstruct := inside_structural_none hpf hfloor hmarker (c:=':') (by decide)
    have hfa := flow_other_none (s:=p) (Or.inr rfl) (colon_adjacency hsel)
    have hrecipe : Recipe s (some t) :=
      .indicator hp (inside_landing_guards _ _ hf) hstruct
        (inside_content_guards _ hpf hdp) (by simpa [had] using hfa) (by simpa [had] using hd)
    have hpSync := prep_sync path hphase (fun _ => hreal hnonempty) hp
    have hslots := preprocess_preserves_AllKeysPlaceholderInv _ _ _ hp (L4YAML.Proofs.IndentReplay.scanBundle_of_prefix path).akpi
    have hval := colon_dispatch_value hsel hd
    have htSync := flow_value_sync hpSync hpf (prepared_flow_clear_identity path hf hp) hslots hval
    refine ⟨t,hrecipe,r,col,.mid,v,true::tail,?_,Or.inr hnrole,?_,htSync,fun _ => hrreal⟩
    · rw [surf_of_corr (prefix_input (.step path hrecipe.run)) hcorr]
    · rw [hstk]
      exact hrest


#print axioms plan_span_colon
#print axioms tape_seek_colon
#print axioms line_of_receipt
end L4YAML.Tests.Guards.GrammarSpanColonAccept

namespace L4YAML.Tests.Guards.GrammarSpanColonAccept
open L4YAML.Tests.Guards.GrammarKeyLineWitness
open L4YAML.Proofs.FlowAdjacency

/-- Fresh entry flags are a theorem of the actual opener/comma dispatcher,
not a premise guessed from a role label. -/
lemma fresh_flow_flags {s t : ScannerState} {c : Char}
    (hchar : c='[' ∨ c='{' ∨ c=',')
    (hd : scanNextToken_dispatchFlowIndicators s c = .ok (some t)) :
    t.simpleKeyAllowed = true ∧ t.explicitKeyLine = none := by
  replace hd := peel_flowAdj hd
  rcases hchar with rfl | rfl | rfl
  · simp [bind,Except.bind,pure,Except.pure] at hd
    subst t
    exact ⟨rfl,rfl⟩
  · simp [bind,Except.bind,pure,Except.pure] at hd
    subst t
    exact ⟨rfl,rfl⟩
  · simp [bind,Except.bind,pure,Except.pure] at hd
    repeat' split at hd
    all_goals first | contradiction | (simp at hd; subst t)
    rename_i hu
    unfold scanFlowEntry at hu
    simp only [bind,Except.bind] at hu
    repeat' split at hu
    all_goals first | contradiction | (cases hu; exact ⟨rfl,rfl⟩)

/-- At the first significant character of a pending grammar key span, the
real prepare step saves the reservation at its exact original origin. The
key's later native line guard can use this receipt through nested frames. -/
theorem start_note_origin {s p : ScannerState} {c : Char} {land : SurfPos} {n : SpanNote}
    (hf : s.inFlow = true)
    (ha : s.simpleKeyAllowed = true) (he : s.explicitKeyLine = none)
    (hn : n.started = false) (hs : n.started = false → n.origin = land)
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ScannerSurfCorr p land) :
    PreparedOrigin p (some n.origin) := by
  rw [hs hn]
  exact fresh_prepared_origin hf ha he hp hc

#print axioms fresh_flow_flags
#print axioms start_note_origin
end L4YAML.Tests.Guards.GrammarSpanColonAccept
