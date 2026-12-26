import GrammarTrackedSpanGrammar
import GrammarOriginLedger
open L4YAML L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.GrammarTrackedSpanTape
open L4YAML.Tests.Guards.GrammarRoleTape (Role)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (Fragment)
namespace L4YAML.Tests.Guards.GrammarTrackedSpanCut

/-- One scan can only introduce an origin at the current significant byte
and current collection depth, or discharge an origin at its own colon.
All other live origins remain in the remaining derivation. -/
def Delta (depth : Nat) (q : SurfPos) (before after : List Origin) : Prop :=
  (∀ n ∈ after, n ∈ before ∨ (n.depth = depth ∧ n.start = q)) ∧
  (∀ n ∈ before, n ∈ after ∨ (n.depth = depth ∧ n.colon = q))

lemma Delta.same (d : Nat) (q : SurfPos) (xs : List Origin) : Delta d q xs xs :=
  ⟨fun _ h => .inl h,fun _ h => .inl h⟩
lemma Delta.keep {d q xs ys} (h : Delta d q xs ys) (n : Origin) : Delta d q (n::xs) (n::ys) := by
  constructor <;> intro x hx <;> rcases List.mem_cons.mp hx with rfl | hx
  · exact .inl (by simp)
  · rcases h.1 x hx with h | h
    · exact .inl (by simp [h])
    · exact .inr h
  · exact .inl (by simp)
  · rcases h.2 x hx with h | h
    · exact .inl (by simp [h])
    · exact .inr h
lemma Delta.start {d q ys} (h : Delta d q [] ys) (n : Origin)
    (hd : n.depth=d) (hq : n.start=q) : Delta d q [] (n::ys) := by
  refine ⟨?_,fun _ h => by simp at h⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact .inr ⟨hd,hq⟩
  · exact h.1 x hx
lemma Delta.finish {d q ys} (h : Delta d q [] ys) (n : Origin)
    (hd : n.depth=d) (hq : n.colon=q) : Delta d q [n] ys := by
  refine ⟨?_,?_⟩
  · intro x hx
    rcases h.1 x hx with h | h
    · simp at h
    · exact .inr h
  · intro x hx
    simp at hx
    subst x
    exact .inr ⟨hd,hq⟩

lemma colon_not_idle {k f : SurfPos} (h : GLit ':' k f) : skipSep k ≠ skipSep f := by
  cases h with
  | mk rest col =>
    intro h
    have he := congrArg (fun p : SurfPos => p.chars.length) h
    have hl : (skipSep ⟨rest,col+1⟩).chars.length ≤ rest.length := (skip_suffix _ _ _).length_le
    simp [skipSep,skip] at he hl
    omega

/-- The source zipper is now exact about the entire live-origin lifecycle,
not merely about notes encountered on the next fragment. -/
theorem next {s f : SurfPos} {a b ps qs : List Bool} {u v : Role} {live : List Origin}
    (h : Tape s f a b u v ps qs live) :
    (a=b ∧ ps=qs ∧ RoleRel a u v ∧ skipSep s=skipSep f ∧ live=[]) ∨
    ∃ r k x y rs nextLive, RoleRel a u x ∧ (skipSep s).chars ≠ [] ∧
      Fragment (skipSep s) r a k x y ps rs ∧ Tape r f k b y v rs qs nextLive ∧
      Delta a.length (skipSep s) live nextLive := by
  induction h with
  | nil => exact .inl ⟨rfl,rfl,Or.inr rfl,rfl,rfl⟩
  | atom h =>
    rcases L4YAML.Tests.Guards.GrammarEntryPhaseCut.fragment_next h with h0 | ⟨hf,hn⟩
    · exact .inl ⟨h0.1,h0.2.1,h0.2.2.1,h0.2.2.2,rfl⟩
    · exact .inr ⟨_,_,_,_,_,[],Or.inr rfl,by rw [hf]; exact hn,by rw [hf]; exact h,.nil,Delta.same _ _ _⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 with ⟨rfl,rfl,hsync,hskip,rfl⟩ | ⟨r,k,x,y,rs,ls,hrel,hn,hf,ht,hd⟩
    · rcases ih2 with ⟨rfl,rfl,hsync',hh,_⟩ | ⟨r,k,x,y,rs,ls,hrel,hn,hf,ht,hd⟩
      · exact .inl ⟨rfl,rfl,hsync.trans hsync',hskip.trans hh,rfl⟩
      · rw [←hskip] at hn hf hd
        exact .inr ⟨r,k,x,y,rs,ls,hsync.trans hrel,hn,hf,ht,hd⟩
    · exact .inr ⟨r,k,x,y,rs,ls,hrel,hn,hf,.append ht hr,hd⟩
  | @pending origin k f owner u v w ps qs rs hhead hspan hline hcol hl hr ih1 ih2 =>
    rcases ih1 with ⟨_,rfl,hsync,hskip,_⟩ | ⟨r,d,x,y,ts,ls,hrel,hn,hf,ht,hd⟩
    · rcases ih2 with ⟨_,_,_,hh,_⟩ | ⟨r,d,x,y,ts,ls,hrel,hn,hf,ht,hd⟩
      · exact False.elim (colon_not_idle hcol hh)
      · rw [←hskip] at hn hf hd
        exact .inr ⟨r,d,x,y,ts,ls,hsync.trans hrel,hn,hf,ht,hd⟩
    · let n : Origin := ⟨owner.length,origin,k⟩
      exact .inr ⟨r,d,x,y,ts,n::ls,hrel,hn,hf,.started hhead hspan hline hcol ht hr,
        Delta.start hd n rfl hhead.symm⟩
  | @started origin s k f a b u v w ps qs rs live hhead hspan hline hcol hl hr ih1 ih2 =>
    rcases ih1 with ⟨rfl,rfl,hsync,hskip,rfl⟩ | ⟨r,d,x,y,ts,ls,hrel,hn,hf,ht,hd⟩
    · rcases ih2 with ⟨_,_,_,hh,_⟩ | ⟨r,d,x,y,ts,ls,hrel,hn,hf,ht,hd⟩
      · exact False.elim (colon_not_idle hcol hh)
      · have he : skipSep k = k := by cases hcol; simp [skipSep,skip]
        rw [←hskip] at hn hf hd
        exact .inr ⟨r,d,x,y,ts,ls,hsync.trans hrel,hn,hf,ht,
          Delta.finish hd ⟨a.length,origin,k⟩ rfl (he.symm.trans hskip.symm)⟩
    · exact .inr ⟨r,d,x,y,ts,_,hrel,hn,hf,.started hhead hspan hline hcol ht hr,Delta.keep hd _⟩

#print axioms next
end L4YAML.Tests.Guards.GrammarTrackedSpanCut
