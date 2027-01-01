/-
Private general-degree Multibrot AL6.3. A genuine completed
lower-lower proper fine gap has BOTH physical endpoints on its
actual designated compact island. In particular a true side-trivial
or adjacent hop cannot change between distinct fine islands.
This is derived from the genuine compact-hole lower filters,
not an assumption in the combinatorial class certificate.
-/
module
public import GeneralMultibrot.CanonicalActualProperPhysicalCompletion
public import GeneralMultibrot.CanonicalActualHopMarkCount

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualIntrinsicPathImage
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.CanonicalActualTrivialHopEndpoints
set_option maxHeartbeats 1300000

/-- Both real physical landings of an actual lower-lower ideal
path project to the unique true compact hole of its own AF. -/
theorem actual_lower_lower_physical_endpoints {L Y:Set ℂ}(hL:IsClosed L){P:ℂ→ℂ}{h:ℝ}
    (A:AF Y (𝓝ˢ L) P h){J K:Set ℝ}(β:ProperIdealPath h 0 0 J K)(γ:C(I,ℂ))
    (hγ:∀t∈Ioo (0:I) 1,γ t=P (β.path t)):
    γ 0∈L∧γ 1∈L:=by
  have h0:=actual_proper_inner_completion_on_hole hL A β γ hγ
  let βP:=actualProperPath β
  let α:ProperIdealPath h 0 0 K J:=⟨βP.symm.toContinuousMap,?_,?_,?_⟩
  · have hP:∀t∈Ioo (0:I) 1,(⟨γ,rfl,rfl⟩:Path (γ 0) (γ 1)).symm t=P (α.path t):=by
      intro t ht
      have hRev:unitInterval.symm t∈Ioo (0:I) 1:=by
        change 0<1-(t:ℝ)∧1-(t:ℝ)<1
        exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
      exact hγ _ hRev
    have h1:=actual_proper_inner_completion_on_hole hL A α (⟨γ,rfl,rfl⟩:Path (γ 0) (γ 1)).symm.toContinuousMap hP
    exact ⟨h0,by simpa using h1⟩
  · intro t ht
    have hRev:unitInterval.symm t∈Ioo (0:I) 1:=by
      change 0<1-(t:ℝ)∧1-(t:ℝ)<1
      exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
    exact β.interior _ hRev
  · change (βP.symm 0).re∈K∧(βP.symm 0).im=0
    rw [βP.symm.source]
    exact β.finish
  · change (βP.symm 1).re∈J∧(βP.symm 1).im=0
    rw [βP.symm.target]
    exact β.start

/-- The actual trivial/hop certificate determines the real fine
island of both contacts, and distinct physical islands cannot be
joined by such a class. -/
theorem actual_trivial_hop_keeps_fine_island {ι:Type*}{Y:Set ℂ}{K:ι→Set ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}{b:ℕ}
    (A:∀e,AF Y (𝓝ˢ (K e)) (P e) (h e))(hK:∀e,IsClosed (K e))
    (hDis:Pairwise fun i j=>Disjoint (K i) (K j))
    (l u:ι→Fin b→ℝ)(γ:C(I,ℂ))(hγ:actualTrivialOrHopRep (P:=P) (h:=h) l u γ)
    {i j:ι}(h0:γ 0∈K i)(h1:γ 1∈K j):i=j:=by
  obtain ⟨e,a,b',n,m,β,hx,hy,hβ,hHop⟩:=hγ
  obtain ⟨he0,he1⟩:=actual_lower_lower_physical_endpoints (hK e) (A e) β γ (fun t ht=>(hβ t ht).symm)
  have hEi:e=i:=by by_contra hn;exact disjoint_left.1 (hDis hn) he0 h0
  have hEj:e=j:=by by_contra hn;exact disjoint_left.1 (hDis hn) he1 h1
  exact hEi.symm.trans hEj

end GeneralMultibrot.CanonicalActualTrivialHopEndpoints
