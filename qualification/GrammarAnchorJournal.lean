import GrammarSemanticTape
import L4YAML.Proofs.Production.Acceptance.Properties
import L4YAML.Proofs.Scanner.AnchorReplay
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.LeafBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.SourceEvents
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.AnchorReplay
open L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.GrammarSemanticTape
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarAnchorJournal

/-- The register's name before either anchor/alias content guard runs. -/
def nativeName (p : ScannerState) : String :=
  (collectAnchorNameLoop p.advance "" (p.inputEnd-p.advance.offset)).fst

lemma maximal_from_not {q : SurfPos} (h : GNot (GChar isNsAnchorChar) q) :
    ∀ c, q.chars.head?=some c → ¬isNsAnchorChar c := by
  obtain ⟨cs,col⟩ := q
  cases cs with
  | nil => simp
  | cons d tl =>
    intro c hc
    cases hc
    exact gnot_head h

lemma native_name_span {p : ScannerState} {marker : Char} {q a r : SurfPos}
    (hc : ScannerSurfCorr p q) (hl : GLit marker q a)
    (hname : GPlus (GChar isNsAnchorChar) a r) (hmax : GNot (GChar isNsAnchorChar) r)
    (hnl : marker≠'\n') (hcr : marker≠'\r') :
    (nativeName p).toList=span a r ∧ (span a r).all isAnchorCharBool=true ∧
    ScannerSurfCorr (anchorNameEnd p) r := by
  cases hl with
  | mk cs col =>
    have ha := advance_corr hc hnl hcr
    have hfuel := fuel_of_corr ha
    have hend := (keeps_advance p).2.1
    obtain ⟨t,n,heq,hr,_,_⟩ := collectAnchorNameLoop_accepts (GPlus_toGStar hname)
      (maximal_from_not hmax) p.advance "" (p.inputEnd-p.advance.offset) ha (by omega)
    obtain ⟨u,hu,hn,hall,_⟩ := collectAnchorNameLoop_chars (p.inputEnd-p.advance.offset)
      p.advance _ "" ha (by omega)
    have hrr : u=r := ScannerSurfCorr_unique hu (by rw [heq]; exact hr)
    subst u
    exact ⟨by simpa [nativeName] using hn,hall,by unfold anchorNameEnd; rw [heq]; exact hr⟩

lemma name_alias_event {p : ScannerState} {q r : SurfPos} (hc : ScannerSurfCorr p q)
    (h : SCNsAliasNode q r) : aliasEvents (span q r)=[.useAlias (nativeName p)] ∧
      ScannerSurfCorr (anchorNameEnd p) r := by
  cases h with
  | mk cs col r hname hmax =>
    obtain ⟨hn,hall,hr⟩ := native_name_span hc (.mk _ _) hname hmax (by decide) (by decide)
    have hlen := (GStar_GChar_length (GPlus_toGStar hname))
    refine ⟨?_,hr⟩
    rw [span_cons '*' cs col (col+1) r hlen,aliasEvents_span _ hall,←hn,String.ofList_toList]

lemma name_anchor_event {p : ScannerState} {q r : SurfPos} (hc : ScannerSurfCorr p q)
    (h : SCNsAnchorProperty q r) : anchorEvents (span q r)=[.defineAnchor (nativeName p)] ∧
      ScannerSurfCorr (anchorNameEnd p) r := by
  cases h with
  | mk cs col r hname hmax =>
    obtain ⟨hn,hall,hr⟩ := native_name_span hc (.mk _ _) hname hmax (by decide) (by decide)
    have hlen := (GStar_GChar_length (GPlus_toGStar hname))
    refine ⟨?_,hr⟩
    rw [span_cons '&' cs col (col+1) r hlen,anchorEvents_span _ hall,←hn,String.ofList_toList]

lemma prepared_anchors {s p : ScannerState} {c : Char}
    (h : scanNextToken_preprocess s=.ok (some (p,c))) :
    (adOf p).definedAnchors=s.definedAnchors := by
  have hh := preprocess_da _ _ _ h
  unfold adOf
  split <;> exact hh

lemma dispatch_amp_exact (s t : ScannerState)
    (h : scanNextToken_dispatchContent s '&' = .ok t) :
    t.definedAnchors=s.definedAnchors.push (nativeName s) := by
  unfold scanNextToken_dispatchContent at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · split at h
    · simp at h
    generalize ha : scanAnchorOrAlias s true = r at h
    cases r with
    | error => simp at h
    | ok t' =>
      change Except.ok _ = Except.ok t at h
      have e := Except.ok.inj h
      subst e
      exact congrArg (fun arr => arr.push (nativeName s)) (scanAnchorOrAlias_da s true t' ha)
  · rename_i hne
    exact absurd rfl hne

/-- The entire native register update, independently of token-buffer
bookkeeping. Only a source anchor or document boundary changes it. -/
theorem anchor_step_exact {s t : ScannerState}
    (h : scanNextToken s=.ok (some t)) :
    ∃ p c, scanNextToken_preprocess s=.ok (some (p,c)) ∧
      ((c='&' ∧ t.definedAnchors=s.definedAnchors.push (nativeName (adOf p))) ∨
       (MarkerStep p t ∧ t.definedAnchors=#[]) ∨
       t.definedAnchors=s.definedAnchors) := by
  obtain ⟨p,c,hp,hk⟩ := step_kind h
  refine ⟨p,c,hp,?_⟩
  have hpre := preprocess_da _ _ _ hp
  have had := prepared_anchors hp
  rcases hk with ⟨rfl,_,_,hd⟩|hm|⟨_,hf⟩|⟨_,hi⟩|⟨_,_,hc⟩
  · exact .inr (.inr ((scanDirective_da _ _ hd).trans hpre))
  · have hr : t.definedAnchors=#[] := by
      rcases hm with ⟨_,rfl⟩|⟨_,hd⟩
      · rfl
      · exact scanDocumentEnd_da _ _ hd
    exact .inr (.inl ⟨hm,hr⟩)
  · exact .inr (.inr ((dispatchFlow_da _ _ _ hf).trans had))
  · exact .inr (.inr ((dispatchBlockIndicators_da _ _ _ hi.2).trans had))
  · by_cases he : c='&'
    · subst c
      left
      refine ⟨rfl,?_⟩
      exact (dispatch_amp_exact (adOf p) t hc.2.2).trans
        (congrArg (fun arr => arr.push (nativeName (adOf p))) had)
    · exact .inr (.inr ((dispatchContent_da _ _ _ he hc.2.2).trans had))

/-- The actual guard uses the exact name in the selected source alias
event, not a string inferred from a token label or its length. -/
theorem alias_guard_of_source_event {i : String} {s p : ScannerState} {q r : SurfPos}
    {name : String} {env : Env} {rest : List Event}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,'*')))
    (hc : ScannerSurfCorr p q) (h : TCNsAliasNode q r [.useAlias name])
    (hwf : WellFormedFrom env (.useAlias name :: rest))
    (halign : ∀ a, a∈env.anchors ↔ a∈s.definedAnchors.toList) :
    (adOf p).definedAnchors.any (· == nativeName (adOf p))=true := by
  have hcorr := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hc
  have he := (name_alias_event hcorr h.1).1
  have hname : nativeName (adOf p)=name := by rw [←h.2] at he; exact (Event.useAlias.inj (List.cons.inj he).1).symm
  have ha : name∈env.anchors := hwf.1
  rw [prepared_anchors hp,hname]
  have hn := (halign name).mp ha
  simpa [Array.any_eq_true,Array.mem_iff_getElem] using hn

#print axioms name_alias_event
#print axioms name_anchor_event
#print axioms anchor_step_exact
#print axioms alias_guard_of_source_event
end L4YAML.Tests.Guards.GrammarAnchorJournal
