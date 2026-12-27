import GrammarFlowFollowTape
import GrammarFlowLayout
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Tests.Guards.GrammarContextTape (inside)
open L4YAML.Tests.Guards.GrammarFlowFollowTape (FlowGuard SafeEnd safeTag safeSingle safeSep safeColon safeComma safeOptSep)
namespace L4YAML.Tests.Guards.GrammarGuardedLayout

/-- A floor-indexed original flow path that retains guards on each
lexical edge. Unlike a weak layout path it cannot split a plain scalar. -/
inductive GuardedEdge (n : Nat) : SurfPos → SurfPos → Prop where
  | sep {c s m} : SSeparate n c s m → GuardedEdge n s m
  | plain {c s m} : SNsPlain n c s m → FlowGuard n c s m → GuardedEdge n s m
  | quotedSingle {c s m} : SCSingleQuoted n c s m → NotQuote m → GuardedEdge n s m
  | quotedDouble {c s m} : SCDoubleQuoted n c s m → GuardedEdge n s m
  | tag {s m} : SCNsTagProperty s m → TagStop m → GuardedEdge n s m
  | anchor {s m} : SCNsAnchorProperty s m → GuardedEdge n s m
  | alias {s m} : SCNsAliasNode s m → GuardedEdge n s m
  | colon {s m} : GLit ':' s m → GuardedEdge n s m
  | question {s m} : GLit '?' s m → GuardedEdge n s m
  | comma {s m} : GLit ',' s m → GuardedEdge n s m
  | seqOpen {s m} : GLit '[' s m → GuardedEdge n s m
  | seqClose {s m} : GLit ']' s m → GuardedEdge n s m
  | mapOpen {s m} : GLit '{' s m → GuardedEdge n s m
  | mapClose {s m} : GLit '}' s m → GuardedEdge n s m

def GuardedPath (n : Nat) (s m : SurfPos) := GStar (GuardedEdge n) s m
lemma one {n s m} (h : GuardedEdge n s m) : GuardedPath n s m := .cons _ _ _ h (.nil _)
lemma join {n s m f} (a : GuardedPath n s m) (b : GuardedPath n m f) : GuardedPath n s f := by
  induction a with
  | nil => exact b
  | cons _ _ _ h _ ih => exact .cons _ _ _ h (ih b)
lemma onePlain {n c s m} (h : SNsPlain n c s m) (hf : FlowGuard n c s m) : GuardedPath n s m := one (.plain h hf)
lemma surroundSeq {n s a b f} (l : GLit '[' s a) (h : GuardedPath n a b) (r : GLit ']' b f) :
    GuardedPath n s f := join (one (.seqOpen l)) (join h (one (.seqClose r)))
lemma surroundMap {n s a b f} (l : GLit '{' s a) (h : GuardedPath n a b) (r : GLit '}' b f) :
    GuardedPath n s f := join (one (.mapOpen l)) (join h (one (.mapClose r)))
lemma opt {n : Nat} {P : SurfPos → SurfPos → Prop} (liftP : ∀ {s m}, P s m → GuardedPath n s m)
    {s m} (h : GOpt P s m) : GuardedPath n s m := by
  cases h with
  | none => exact .nil _
  | some _ h => exact liftP h

lemma props {n c s m ev} (h : TCNsProperties n c s m ev) (hm : SafeEnd m) : GuardedPath n s m := by
  cases h with
  | tagFirst _ _ _ _ _ h1 h2 =>
    cases h2 with
    | none => exact one (.tag h1.1 (safeTag h1.1 hm))
    | some _ _ _ hu =>
      cases hu with
      | mk _ _ _ _ _ hs ha =>
        exact join (one (.tag h1.1 (safeTag h1.1 (safeSep hs.1))))
          (join (one (.sep hs.1)) (one (.anchor ha.1)))
  | anchorFirst _ _ _ _ _ h1 h2 =>
    cases h2 with
    | none => exact one (.anchor h1.1)
    | some _ _ _ hu =>
      cases hu with
      | mk _ _ _ _ _ hs ht =>
        exact join (one (.anchor h1.1))
          (join (one (.sep hs.1)) (one (.tag ht.1 (safeTag ht.1 hm))))


mutual
lemma tFlowNodeGuarded {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowNode n c s m ev → SafeEnd m → (inside c = true → FStop n c m) → GuardedPath n s m
  | .alias _ _ _ _ _ h0, hm, hf => one (.alias h0.1)
  | .content _ _ _ _ _ h0, hm, hf => tFlowContentGuarded h0 (by safe_boundary) hf
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 _ h3, hm, hf => join (props h0 (by safe_boundary)) (join (one (.sep h1)) (tFlowContentGuarded h3 (by safe_boundary) hf))
  | .propsEmpty _ _ _ _ _ h0, hm, hf => props h0 (by safe_boundary)
lemma tFlowContentGuarded {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowContent n c s m ev → SafeEnd m → (inside c = true → FStop n c m) → GuardedPath n s m
  | .plain _ _ _ _ h0, hm, hf => onePlain h0 hf
  | .flowSeq _ _ _ _ _ h0, hm, hf => tFlowSequenceGuarded h0 (by safe_boundary)
  | .flowMap _ _ _ _ _ h0, hm, hf => tFlowMappingGuarded h0 (by safe_boundary)
  | .singleQ _ _ _ _ h0, hm, hf => one (.quotedSingle h0 (safeSingle h0 (by safe_boundary)))
  | .doubleQ _ _ _ _ h0, hm, hf => one (.quotedDouble h0)
lemma tCFlowJsonContentGuarded {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TCFlowJsonContent n c s m ev → SafeEnd m → GuardedPath n s m
  | .flowSeq _ _ _ _ _ h0, hm => tFlowSequenceGuarded h0 (by safe_boundary)
  | .flowMap _ _ _ _ _ h0, hm => tFlowMappingGuarded h0 (by safe_boundary)
  | .singleQ _ _ _ _ h0, hm => one (.quotedSingle h0 (safeSingle h0 (by safe_boundary)))
  | .doubleQ _ _ _ _ h0, hm => one (.quotedDouble h0)
lemma tCFlowJsonNodeGuarded {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TCFlowJsonNode n c s m ev → SafeEnd m → GuardedPath n s m
  | .content _ _ _ _ _ h0, hm => tCFlowJsonContentGuarded h0 (by safe_boundary)
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 h2, hm => join (props h0 (by safe_boundary)) (join (one (.sep h1)) (tCFlowJsonContentGuarded h2 (by safe_boundary)))
lemma tFlowSequenceGuarded {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowSequence n c s m ev → SafeEnd m → GuardedPath n s m
  | .empty _ _ _ _ _ _ h0 h1 h2, hm => surroundSeq h0 (opt (fun h => one (.sep h)) h1) h2
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3, hm => surroundSeq h0 (join (opt (fun h => one (.sep h)) h1) (tFlowSeqEntriesGuarded h2 (by safe_boundary) (litStop_of_lit h3 (by simp)))) h3
lemma tFlowSeqEntriesGuarded {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowSeqEntries n c s m ev → SafeEnd m → EStop m → GuardedPath n s m
  | .single _ _ _ _ _ _ h0 h1, hm, hf => join (tFlowSeqEntryGuarded h0 (by safe_boundary) ⟨_,h1,hf⟩) (opt (fun h => one (.sep h)) h1)
  | .consMore _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => join (tFlowSeqEntryGuarded h0 (safeOptSep h1 (safeComma h2)) ⟨_,h1,litStop_of_lit h2 (by simp)⟩) (join (opt (fun h => one (.sep h)) h1) (join (one (.comma h2)) (join (opt (fun h => one (.sep h)) h3) (tFlowSeqEntriesGuarded h4 (by safe_boundary) hf))))
  | .consEnd _ _ _ _ _ _ _ _ h0 h1 h2 h3, hm, hf => join (tFlowSeqEntryGuarded h0 (safeOptSep h1 (safeComma h2)) ⟨_,h1,litStop_of_lit h2 (by simp)⟩) (join (opt (fun h => one (.sep h)) h1) (join (one (.comma h2)) (opt (fun h => one (.sep h)) h3)))
lemma tFlowSeqEntryGuarded {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowSeqEntry n c s m ev → SafeEnd m → EFollow n c m → GuardedPath n s m
  | .node _ _ _ _ _ h0, hm, hf => tFlowNodeGuarded h0 (by safe_boundary) (fun _ => efollow_fstop hf)
  | .pairValue _ _ _ _ _ _ _ _ _ _ h0 h1 _ _ h3 h4 h5, hm, hf => join (tFlowNodeGuarded h0 (safeOptSep h1 (safeColon h3)) (fun _ => key_fstop h1 h3 (Or.inr ⟨_,h4,h5⟩) hf)) (join (opt (fun h => one (.sep h)) h1) (join (one (.colon h3)) (join (one (.sep h4)) (tFlowNodeGuarded h5 (by safe_boundary) (fun _ => efollow_fstop hf)))))
  | .pairEmpty _ _ _ _ _ _ _ h0 h1 _ _ h3, hm, hf => join (tFlowNodeGuarded h0 (safeOptSep h1 (safeColon h3)) (fun _ => key_fstop h1 h3 (Or.inl ⟨rfl,rfl⟩) hf)) (join (opt (fun h => one (.sep h)) h1) (one (.colon h3)))
  | .pairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 _ _ h3 h4 h5, hm, hf => join (tCFlowJsonNodeGuarded h0 (safeOptSep h1 (safeColon h3))) (join (opt (fun h => one (.sep h)) h1) (join (one (.colon h3)) (join (opt (fun h => one (.sep h)) h4) (tFlowNodeGuarded h5 (by safe_boundary) (fun _ => efollow_fstop hf)))))
  | .explicitPairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hm, hf => join (one (.question h0)) (join (one (.sep h1)) (join (tCFlowJsonNodeGuarded h2 (safeOptSep h3 (safeColon h4))) (join (opt (fun h => one (.sep h)) h3) (join (one (.colon h4)) (join (opt (fun h => one (.sep h)) h5) (tFlowNodeGuarded h6 (by safe_boundary) (fun _ => efollow_fstop hf)))))))
  | .explicitPairValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hm, hf => join (one (.question h0)) (join (one (.sep h1)) (join (tFlowNodeGuarded h2 (safeOptSep h3 (safeColon h4)) (fun _ => key_fstop h3 h4 (Or.inr ⟨_,h5,h6⟩) hf)) (join (opt (fun h => one (.sep h)) h3) (join (one (.colon h4)) (join (one (.sep h5)) (tFlowNodeGuarded h6 (by safe_boundary) (fun _ => efollow_fstop hf)))))))
  | .explicitPairEmpty _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => join (one (.question h0)) (join (one (.sep h1)) (join (tFlowNodeGuarded h2 (safeOptSep h3 (safeColon h4)) (fun _ => key_fstop h3 h4 (Or.inl ⟨rfl,rfl⟩) hf)) (join (opt (fun h => one (.sep h)) h3) (one (.colon h4)))))
  | .explicitPairKeyOnly _ _ _ _ _ _ _ h0 h1 h2, hm, hf => join (one (.question h0)) (join (one (.sep h1)) (tFlowNodeGuarded h2 (by safe_boundary) (fun _ => efollow_fstop hf)))
  | .explicitPairEmptyNodes _ _ _ _ _ h0 h1, hm, hf => join (one (.question h0)) (one (.sep h1))
  | .emptyKeyValue _ _ _ _ _ _ _ h0 h1 h2, hm, hf => join (one (.colon h0)) (join (one (.sep h1)) (tFlowNodeGuarded h2 (by safe_boundary) (fun _ => efollow_fstop hf)))
  | .emptyKeyEmpty _ _ _ _ h0, hm, hf => one (.colon h0)
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => join (one (.question h0)) (join (one (.sep h1)) (join (one (.colon h2)) (join (one (.sep h3)) (tFlowNodeGuarded h4 (by safe_boundary) (fun _ => efollow_fstop hf)))))
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2, hm, hf => join (one (.question h0)) (join (one (.sep h1)) (one (.colon h2)))
lemma tFlowMappingGuarded {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowMapping n c s m ev → SafeEnd m → GuardedPath n s m
  | .empty _ _ _ _ _ _ h0 h1 h2, hm => surroundMap h0 (opt (fun h => one (.sep h)) h1) h2
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3, hm => surroundMap h0 (join (opt (fun h => one (.sep h)) h1) (tFlowMapEntriesGuarded h2 (by safe_boundary) (litStop_of_lit h3 (by simp)))) h3
lemma tFlowMapEntriesGuarded {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowMapEntries n c s m ev → SafeEnd m → EStop m → GuardedPath n s m
  | .single _ _ _ _ _ _ h0 h1, hm, hf => join (tFlowMapEntryGuarded h0 (by safe_boundary) ⟨_,h1,hf⟩) (opt (fun h => one (.sep h)) h1)
  | .consMore _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => join (tFlowMapEntryGuarded h0 (safeOptSep h1 (safeComma h2)) ⟨_,h1,litStop_of_lit h2 (by simp)⟩) (join (opt (fun h => one (.sep h)) h1) (join (one (.comma h2)) (join (opt (fun h => one (.sep h)) h3) (tFlowMapEntriesGuarded h4 (by safe_boundary) hf))))
  | .consEnd _ _ _ _ _ _ _ _ h0 h1 h2 h3, hm, hf => join (tFlowMapEntryGuarded h0 (safeOptSep h1 (safeComma h2)) ⟨_,h1,litStop_of_lit h2 (by simp)⟩) (join (opt (fun h => one (.sep h)) h1) (join (one (.comma h2)) (opt (fun h => one (.sep h)) h3)))
lemma tFlowMapEntryGuarded {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowMapEntry n c s m ev → SafeEnd m → EFollow n c m → GuardedPath n s m
  | .explicitValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hm, hf => join (one (.question h0)) (join (one (.sep h1)) (join (tFlowNodeGuarded h2 (safeOptSep h3 (safeColon h4)) (fun _ => key_fstop h3 h4 (Or.inr ⟨_,h5,h6⟩) hf)) (join (opt (fun h => one (.sep h)) h3) (join (one (.colon h4)) (join (one (.sep h5)) (tFlowNodeGuarded h6 (by safe_boundary) (fun _ => efollow_fstop hf)))))))
  | .explicitEmpty _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => join (one (.question h0)) (join (one (.sep h1)) (join (tFlowNodeGuarded h2 (safeOptSep h3 (safeColon h4)) (fun _ => key_fstop h3 h4 (Or.inl ⟨rfl,rfl⟩) hf)) (join (opt (fun h => one (.sep h)) h3) (one (.colon h4)))))
  | .explicitKeyOnly _ _ _ _ _ _ _ h0 h1 h2, hm, hf => join (one (.question h0)) (join (one (.sep h1)) (tFlowNodeGuarded h2 (by safe_boundary) (fun _ => efollow_fstop hf)))
  | .implicitValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => join (tFlowNodeGuarded h0 (safeOptSep h1 (safeColon h2)) (fun _ => key_fstop h1 h2 (Or.inr ⟨_,h3,h4⟩) hf)) (join (opt (fun h => one (.sep h)) h1) (join (one (.colon h2)) (join (one (.sep h3)) (tFlowNodeGuarded h4 (by safe_boundary) (fun _ => efollow_fstop hf)))))
  | .implicitEmpty _ _ _ _ _ _ _ h0 h1 h2, hm, hf => join (tFlowNodeGuarded h0 (safeOptSep h1 (safeColon h2)) (fun _ => key_fstop h1 h2 (Or.inl ⟨rfl,rfl⟩) hf)) (join (opt (fun h => one (.sep h)) h1) (one (.colon h2)))
  | .jsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => join (tCFlowJsonNodeGuarded h0 (safeOptSep h1 (safeColon h2))) (join (opt (fun h => one (.sep h)) h1) (join (one (.colon h2)) (join (opt (fun h => one (.sep h)) h3) (tFlowNodeGuarded h4 (by safe_boundary) (fun _ => efollow_fstop hf)))))
  | .explicitJsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hm, hf => join (one (.question h0)) (join (one (.sep h1)) (join (tCFlowJsonNodeGuarded h2 (safeOptSep h3 (safeColon h4))) (join (opt (fun h => one (.sep h)) h3) (join (one (.colon h4)) (join (opt (fun h => one (.sep h)) h5) (tFlowNodeGuarded h6 (by safe_boundary) (fun _ => efollow_fstop hf)))))))
  | .bareKey _ _ _ _ _ h0, hm, hf => tFlowNodeGuarded h0 (by safe_boundary) (fun _ => efollow_fstop hf)
  | .emptyKeyValue _ _ _ _ _ _ _ h0 h1 h2, hm, hf => join (one (.colon h0)) (join (one (.sep h1)) (tFlowNodeGuarded h2 (by safe_boundary) (fun _ => efollow_fstop hf)))
  | .emptyKeyEmpty _ _ _ _ h0, hm, hf => one (.colon h0)
  | .explicitEmptyNodes _ _ _ _ _ h0 h1, hm, hf => join (one (.question h0)) (one (.sep h1))
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => join (one (.question h0)) (join (one (.sep h1)) (join (one (.colon h2)) (join (one (.sep h3)) (tFlowNodeGuarded h4 (by safe_boundary) (fun _ => efollow_fstop hf)))))
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2, hm, hf => join (one (.question h0)) (join (one (.sep h1)) (one (.colon h2)))
end

/-- Forgetting only the lexical guards recovers the existing physical floor
path. The guarded path itself retains the exact plain-scalar stop. -/
lemma GuardedEdge.erase {n s m} (h : GuardedEdge n s m) :
    L4YAML.Tests.Guards.GrammarFlowLayout.Edge n s m := by
  cases h with
  | sep h => exact .sep h
  | plain h _ => exact .plain h
  | quotedSingle h _ => exact .sq h
  | quotedDouble h => exact .dq h
  | tag h _ => exact .tag h
  | anchor h => exact .anchor h
  | alias h => exact .alias h
  | colon h | question h | comma h | seqOpen h | seqClose h | mapOpen h | mapClose h => exact .lit h (by decide)

theorem guarded_next {n : Nat} {s f : SurfPos} (h : GuardedPath n s f) (hs : n ≤ s.col) :
    skipSep s=skipSep f ∨ ∃ r, n ≤ (skipSep s).col ∧ GuardedEdge n (skipSep s) r ∧ GuardedPath n r f := by
  induction h with
  | nil => exact .inl rfl
  | cons _ _ _ he _ ih =>
    rcases he.erase.start with heq | heq
    · rw [heq]; exact ih (he.erase.ge hs)
    · exact .inr ⟨_,heq.symm ▸ hs,heq.symm ▸ he,by assumption⟩

#print axioms guarded_next
#print axioms tFlowSequenceGuarded
#print axioms tFlowMappingGuarded
end L4YAML.Tests.Guards.GrammarGuardedLayout
