module
public import Research.FlowBlock.OpenOrigin
public import Research.FlowBlock.ProofPacket
import all Research.FlowBlock.ProofPacket
public section
namespace FlowBlockResearch.Producer
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.Serialization.TokenEvents
open OwnerWitness.P158 OwnerWitness.P159.W

lemma pinned_at {input : String} {base : SurfPos} {ev_pre : List Event} {s1 : ScannerState}
    (h1 : stateAt input 1 = some s1) (hF : FlowInvAt ⟨input.toList,0⟩ base ev_pre s1) :
    ∀ k s, stateAt input (k+1) = some s →
      (∀ j, j ≤ k → 1 ≤ lvl input (j+1)) → FlowInvAt ⟨input.toList,0⟩ base ev_pre s := by
  intro k
  induction k with
  | zero =>
    intro s hs _
    rw [h1] at hs
    cases hs
    exact hF
  | succ k ih =>
    intro s hs hin
    obtain ⟨prev,hprev,hok⟩ := stateAt_succ hs
    have hl := hin k (by omega)
    simp only [lvl,hprev] at hl
    have hl' := hin (k+1) (by omega)
    simp only [lvl,hs] at hl'
    exact (flow_fold_step_pinned _ base ev_pre prev s hok hl
      (ih prev hprev (fun j hj => hin j (by omega)))).1 hl'

/-- Every first-open walk preserves its actual opening position and pre-open
trace through arbitrary nested interiors, then returns the completed T node. -/
lemma close_origin_of_walk_named {input : String} {k : Nat} (hw : walkB input k = true) :
    ∃ base ev_pre sc, stateAt input (k+2) = some sc ∧ base.chars <:+ input.toList ∧
      TDepth0 ⟨input.toList,0⟩ sc ∧ ScanBundle sc ∧ ClosedFlowAt ⟨input.toList,0⟩ base ev_pre sc ∧ ev_pre = [] ∧
      ∃ prep c, scanNextToken_preprocess (scanSeed input) = .ok (some (prep,c)) ∧ ScannerSurfCorr prep base := by
  have h := hw
  simp only [walkB,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  obtain ⟨⟨hB,hin⟩,hend⟩ := h
  have hl1 := hin 0 (by omega)
  cases hs1 : stateAt input 1 with
  | none => simp [lvl,hs1] at hl1
  | some s1 =>
    simp only [lvl,hs1] at hl1
    obtain ⟨s0,h0,hok⟩ := stateAt_succ hs1
    cases h0
    obtain ⟨base,ev_pre,hF,prep,c,hpre,hcorr,hgo_pre⟩ :=
      flow_open_step_named _ _ s1 hok (scanSeed_depth0 input).1 hl1
        (fun prep c hp => seed_openFacts input prep c (seedGo_spec hB prep c hp))
    have hempty : ev_pre = [] := congrArg Prod.fst (hgo_pre.symm.trans (seedGo_spec hB prep c hpre))
    have hinp : prep.input = input := by
      rw [TabIndentBridge.preprocess_input hpre]
      unfold scanSeed
      split
      · unfold ScannerState.consumeBOM
        dsimp only
        rw [advance_input]
        rfl
      · rfl
    obtain ⟨before,hbefore,hbytes⟩ := hcorr.input_prefix
    rw [hinp] at hbefore
    have hbase : base.chars <:+ input.toList := ⟨before,hbefore.symm⟩
    cases hs : stateAt input (k+2) with
    | none => rw [hs] at hend; cases hend
    | some sc =>
      rw [hs] at hend
      have hzero : sc.flowLevel = 0 := by simpa using hend
      obtain ⟨prev,hprev,hok⟩ := stateAt_succ hs
      have hl := hin k (by omega)
      simp only [lvl,hprev] at hl
      have hpinned := pinned_at hs1 hF k prev hprev (fun j hj => hin j (by omega))
      obtain ⟨hdepth,hbundle,hclosed⟩ := (flow_fold_step_pinned _ base ev_pre prev sc hok hl hpinned).2 hzero
      exact ⟨base,ev_pre,sc,rfl,hbase,hdepth,hbundle,hclosed,hempty,prep,c,hpre,hcorr⟩

lemma close_origin_of_walk {input : String} {k : Nat} (hw : walkB input k = true) :
    ∃ base ev_pre sc, stateAt input (k+2) = some sc ∧ base.chars <:+ input.toList ∧
      TDepth0 ⟨input.toList,0⟩ sc ∧ ScanBundle sc ∧ ClosedFlowAt ⟨input.toList,0⟩ base ev_pre sc ∧ ev_pre = [] := by
  obtain ⟨base,ev_pre,sc,hs,hbase,hd,hb,hc,he,_⟩ := close_origin_of_walk_named hw
  exact ⟨base,ev_pre,sc,hs,hbase,hd,hb,hc,he⟩

@[expose] def keyWalkB (input : String) (k : Nat) : Bool :=
  walkB input k && (input.toList.all fun c => c != '\n' && c != '\r') &&
    (match stateAt input (k+2) with | some s => decide (s.peek? = some ':') | none => false)

/-- The missing key is PRODUCED from the real flow walk, not supplied as a
premise. This scope is first-open, globally single-line inputs with an immediate
colon. Properties inside collections are covered; a property before the opening
bracket needs its pendingProps producer and is outside this theorem's scope. -/
lemma key_of_keyWalkB_named {input : String} {k : Nat} (h : keyWalkB input k = true) :
    ∃ base finish events sc,
      stateAt input (k+2) = some sc ∧ ScannerSurfCorr sc finish ∧
      TImplicitKey base finish events ∧ goOut sc.tokens.toList [] = (events, []) ∧
      base.chars <:+ input.toList ∧
      ∃ prep c, scanNextToken_preprocess (scanSeed input) = .ok (some (prep,c)) ∧ ScannerSurfCorr prep base := by
  simp only [keyWalkB,Bool.and_eq_true] at h
  obtain ⟨⟨hw,hline⟩,hpeek⟩ := h
  obtain ⟨base,ev_pre,sc,hs,hbase,_,_,hclosed,hempty,horigin⟩ := close_origin_of_walk_named hw
  subst ev_pre
  obtain ⟨finish,events,floor,hcorr,hnode,hgo,_⟩ := hclosed
  rw [hs] at hpeek
  have hp : sc.peek? = some ':' := by simpa using hpeek
  have hmore : sc.offset < sc.inputEnd := by
    by_cases hn : sc.offset < sc.inputEnd
    · exact hn
    · have : sc.peek? = none := by simp [ScannerState.peek?,hn]
      rw [this] at hp
      cases hp
  have hlive : ¬ atEnd finish := by
    intro he
    obtain ⟨c,rest,hchars,_⟩ := peek_corr sc finish hcorr hmore
    rw [he] at hchars
    cases hchars
  have hnobreak : ¬ BreakBetween base finish := by
    rintro ⟨span,hspan,c,hmem,hbreak⟩
    obtain ⟨before,hbefore⟩ := hbase
    have hcmem : c ∈ input.toList := by
      rw [← hbefore,hspan]
      simp [hmem]
    have hc := (List.all_eq_true.mp hline) c hcmem
    simp only [Bool.and_eq_true,bne_iff_ne] at hc
    exact (by simpa [CharPredicates.isLineBreakProp, CharPredicates.isLineFeedProp,
      CharPredicates.isCarriageReturnProp] using hbreak : c = '\n' ∨ c = '\r').elim hc.1 hc.2
  exact ⟨base,finish,events,sc,hs,hcorr,
    TraceKeyLift.implicitKey_of_flow (.content _ _ _ _ _ hnode) hnobreak hlive (.none _),by simpa using hgo,hbase,horigin⟩

/-- Compatibility projection; the named version also exposes the exact opening
preprocess state so a downstream block proof can identify the key's start. -/
lemma key_of_keyWalkB {input : String} {k : Nat} (h : keyWalkB input k = true) :
    ∃ base finish events sc,
      stateAt input (k+2) = some sc ∧ ScannerSurfCorr sc finish ∧
      TImplicitKey base finish events ∧ goOut sc.tokens.toList [] = (events, []) ∧
      base.chars <:+ input.toList := by
  obtain ⟨base,finish,events,sc,hs,hcorr,hkey,hgo,hbase,_⟩ := key_of_keyWalkB_named h
  exact ⟨base,finish,events,sc,hs,hcorr,hkey,hgo,hbase⟩

#print axioms close_origin_of_walk
#print axioms key_of_keyWalkB
end FlowBlockResearch.Producer
