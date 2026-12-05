/- Before-proof target: construct the mapping origin for first root flow keys
from actual seed preprocessing, rather than assume that origin. Predict that
the domain includes comments and nested/anchored interiors at column zero, but
excludes later opens, top-level property prefixes and indented root keys.
The actual full colon step and dispatcher must agree; no grammatical premise
is hidden in the executable domain. This is one producer family, not all B. -/
module
public import Research.FlowBlock.FlowToColon
import all Research.FlowBlock.ProofPacket
public meta import Research.FlowBlock.ProofPacket
public meta import Research.FlowBlock.SavedFlowKey
public meta import Research.FlowBlock.LocalKeySpan
public meta import L4YAML.Scanner.Scanner
public section
namespace FlowBlockResearch.RootProducer
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.FlowSync
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.Serialization.TokenEvents
open OwnerWitness.P158 OwnerWitness.P159.W SavedFlowKey LocalKeySpan

lemma white_to_zero {a b : SurfPos} (h : GStar SSWhite a b) (zero : b.col = 0) : a = b := by
  cases h with
  | nil => rfl
  | cons a mid b white rest =>
    have bound := gstar_white_col_le rest
    cases white <;> simp only at bound <;> omega

/-- The first root mapping route is supplied by the actual seed prefix and
preprocessing separation. No key or mapping continuation is supplied. -/
lemma origin_of_preprocess {input : String} {prep : ScannerState} {c : Char} {base : SurfPos}
    (hpre : scanNextToken_preprocess (scanSeed input) = .ok (some (prep,c)))
    (corr : ScannerSurfCorr prep base) (column : base.col = 0) :
    MappingOrigin ⟨input.toList,0⟩ base base [] := by
  obtain ⟨seed,_,hcorr,hcol,hprefix⟩ := initial_stream_and_prefix input
  change ScannerSurfCorr (scanSeed input) seed at hcorr
  obtain ⟨mid,whiteEnd,actual,comments,_,whites,_,hactual,hpeek⟩ :=
    preprocess_some_ssl_comments_col0 (scanSeed input) seed prep c hcorr hcol hpre
  have he : actual = whiteEnd := by
    rcases hpeek with he | he
    · exact he
    · rw [preprocess_some_peek hpre] at he; cases he
  have he' : whiteEnd = base := he.symm.trans (ScannerSurfCorr_unique hactual corr)
  have hm : mid = base := (white_to_zero whites (he'.symm ▸ column)).trans he'
  rw [hm] at comments
  refine ⟨base,seed,[],[],[],?_,?_,.bare rfl,rfl,?_⟩
  · exact .single _ _ _ _ [] [] hprefix (.none _) (.nil _)
  · rw [column]; exact .zero _
  · intro finish events entries
    have block := TBlockNode.blockMap 0 .blockIn 0 seed seed base finish [] events
      (.none _) comments (by simpa [column] using entries)
    simpa using TLYamlStream.bareRoute hprefix finish events block

lemma seed_sync (input : String) : FlowSync (scanSeed input) := by
  unfold scanSeed
  split
  · exact FlowSync.consumeBOM _ (FlowSync.emit _ _ (FlowSync_mk' input))
  · exact FlowSync.emit _ _ (FlowSync_mk' input)

/-- Carry the joined grammatical origin and actual saved key through every
interior of the first root walk. -/
lemma mapping_at {input : String} {base : SurfPos} {first : ScannerState}
    (hfirst : stateAt input 1 = some first)
    (inv : FlowToColon.KeyMappingFlowAt ⟨input.toList,0⟩ base base [] first) :
    ∀ n sc, stateAt input (n+1) = some sc →
      (∀ j, j ≤ n → 1 ≤ lvl input (j+1)) →
      FlowToColon.KeyMappingFlowAt ⟨input.toList,0⟩ base base [] sc := by
  intro n
  induction n with
  | zero =>
    intro sc hs _
    rw [hfirst] at hs; cases hs
    exact inv
  | succ n ih =>
    intro sc hs positive
    obtain ⟨prev,hprev,hstep⟩ := stateAt_succ hs
    have previous := ih prev hprev (fun j hj => positive j (by omega))
    have inside := positive n (by omega)
    simp only [lvl,hprev] at inside
    have outside := positive (n+1) (by omega)
    simp only [lvl,hs] at outside
    exact (FlowToColon.preserve previous hstep inside).1 outside

/-- A computable actual-producer domain. The root has column zero; the saved
record's column is read immediately after opening and then preserved, not
recovered at the close. Both colon executions must return the same state. -/
@[expose] def rootKeyColonB (input : String) (k : Nat) : Bool :=
  localKeyWalkB input k &&
    match scanNextToken_preprocess (scanSeed input),stateAt input 1,stateAt input (k+2) with
    | .ok (some (prep,_)),some first,some closed =>
      decide (prep.col = 0 ∧ (baseKey first).pos.col = 0) &&
        match scanNextToken closed,scanNextToken_dispatchBlockIndicators closed ':' with
        | .ok (some out),.ok (some dispatched) => decide (out = dispatched)
        | _,_ => false
    | _,_,_ => false

/-- Produce the missing mapping origin and consume the full actual colon
transition on every input in the declared root domain. All grammatical key,
continuation, cursor, slot and saved-column evidence is constructed. -/
lemma colon_of_rootWalk {input : String} {k : Nat} (checked : rootKeyColonB input k = true) :
    ∃ closed out, stateAt input (k+2) = some closed ∧
      scanNextToken closed = .ok (some out) ∧ stateAt input (k+3) = some out ∧
      TDepth0 ⟨input.toList,0⟩ out := by
  simp only [rootKeyColonB,Bool.and_eq_true] at checked
  obtain ⟨localWalk,read⟩ := checked
  have localSpec := localWalk
  simp only [localKeyWalkB,Bool.and_eq_true] at localSpec
  obtain ⟨walk,localRead⟩ := localSpec
  obtain ⟨base,events,closed,hclosed,_,_,_,_,hevents,prep,c,hpre,corr⟩ :=
    Producer.close_origin_of_walk_named walk
  subst events
  have walkSpec := walk
  simp only [walkB,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at walkSpec
  obtain ⟨⟨seedGo,positive⟩,zeroRead⟩ := walkSpec
  have firstPositive := positive 0 (by omega)
  cases hfirst : stateAt input 1 with
  | none => simp [lvl,hfirst] at firstPositive
  | some first =>
    rw [hpre,hfirst,hclosed] at read
    simp only [Bool.and_eq_true,decide_eq_true_eq] at read
    obtain ⟨⟨prepCol,keyCol⟩,colonRead⟩ := read
    have baseCol : base.col = 0 := corr.col_eq.trans prepCol
    have origin := origin_of_preprocess hpre corr baseCol
    simp only [lvl,hfirst] at firstPositive
    obtain ⟨seed,hseed,hopen⟩ := stateAt_succ hfirst
    change some (scanSeed input) = some seed at hseed
    cases hseed
    obtain ⟨base',events',flow,prep',c',hpre',corr',hgo'⟩ :=
      flow_open_step_named _ _ first hopen (scanSeed_depth0 input).1 firstPositive
        (fun prep c hp => seed_openFacts input prep c (seedGo_spec seedGo prep c hp))
    rw [hpre] at hpre'
    cases hpre'
    have hb : base' = base := ScannerSurfCorr_unique corr' corr
    subst base'
    have he : events' = [] := congrArg Prod.fst
      (hgo'.symm.trans (seedGo_spec seedGo prep c hpre))
    subst events'
    have firstInv : FlowToColon.KeyMappingFlowAt ⟨input.toList,0⟩ base base [] first :=
      ⟨flow,origin,FlowSync_scanNextToken _ _ (seed_sync input) hopen,by simpa [baseCol] using keyCol⟩
    obtain ⟨previous,hprevious,hclose⟩ := stateAt_succ hclosed
    have previousInv := mapping_at hfirst firstInv k previous hprevious
      (fun j hj => positive j (by omega))
    have inside := positive k (by omega)
    simp only [lvl,hprevious] at inside
    rw [hclosed] at zeroRead
    have zero : closed.flowLevel = 0 := by simpa using zeroRead
    obtain ⟨ownerClosed,ownerState,_,ownerBundle⟩ := close_of_walkB walk
    rw [hclosed] at ownerState
    cases ownerState
    obtain ⟨_,_,completed,heldOrigin,column⟩ :=
      (FlowToColon.preserve previousInv hclose inside).2 zero
    rw [hpre,hclosed] at localRead
    simp only [Bool.and_eq_true,decide_eq_true_eq] at localRead
    obtain ⟨peek,span⟩ := localRead
    rw [remaining_corr corr] at span
    cases hstep : scanNextToken closed with
    | error err => rw [hstep] at colonRead; cases colonRead
    | ok result =>
      cases result with
      | none => rw [hstep] at colonRead; cases colonRead
      | some out =>
        rw [hstep] at colonRead
        cases hdispatch : scanNextToken_dispatchBlockIndicators closed ':' with
        | error err => rw [hdispatch] at colonRead; cases colonRead
        | ok result =>
          cases result with
          | none => rw [hdispatch] at colonRead; cases colonRead
          | some dispatched =>
            rw [hdispatch] at colonRead
            have heq : out = dispatched := by simpa using colonRead
            subst dispatched
            refine ⟨closed,out,hclosed,hstep,?_,?_⟩
            · change stateAt input ((k+2)+1) = some out
              rw [stateAt,hclosed]
              dsimp only
              rw [hstep]
            · apply heldOrigin.thaw completed ownerBundle column _ peek hdispatch
              intro finish hcorr
              apply spanB_noBreak
              simpa [remaining_corr hcorr] using span

@[expose] def rows : List (String × Nat) :=
  [("[a]: b",1),("[]: b",0),("{}: b",0),("{a: b}: c",3),
   ("[[a], {b: c}]:\n d",9),("[&x a, *x]: b",4),
   ("# leading\n[a]: b",1),("\n\n[a]: b\n",1),("# α\n[é]: |\n  value\n",1)]
lemma rows_checked : (rows.all fun row => rootKeyColonB row.1 row.2) = true := by native_decide
lemma rows_produce (row : String × Nat) (member : row ∈ rows) :
    ∃ closed out, stateAt row.1 (row.2+2) = some closed ∧
      scanNextToken closed = .ok (some out) ∧ stateAt row.1 (row.2+3) = some out ∧
      TDepth0 ⟨row.1.toList,0⟩ out :=
  colon_of_rootWalk ((List.all_eq_true.mp rows_checked) row member)

/-- These require different producer families or fail the local key extent. -/
lemma exclusions : ([("  [a]: b",1),("&x [a]: b",1),("!t [a]: b",1),
    ("k: v\n[a]: b",1),("[a,\n b]: c",3)].all
      fun row => !(rootKeyColonB row.1 row.2)) = true := by native_decide

#print axioms origin_of_preprocess
#print axioms mapping_at
#print axioms colon_of_rootWalk
end FlowBlockResearch.RootProducer
