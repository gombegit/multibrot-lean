/-
Private general-degree Multibrot. Two target vertical representatives
of the same genuine marked far interval lift to the SAME actual
source flower Arc for the chosen physical deck. Both complete source
proper paths retain that exact source far interval, and the proper
homotopy follows by the actual convex strip comparison.
-/
module
public import GeneralMultibrot.CanonicalCoverFarTranslatedClass

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal

lemma actual_arc_far_interval_convex {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ}
    {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h) (b : Arc P h) :
    Convex ℝ b.J := by
  obtain ⟨_,_,_,_,C⟩ := H.cf b.L b.N
  rw [Arc.J,C.Jv_eq b.L.m]
  exact convex_Ioo _ _

/-- Proper source homotopy in one genuine actual marked source far
interval: the class does not change when one chooses a minimizing
target flower representative instead of the initially avoiding one.
The actual degree-and-deck map determining the source Arc is shared
between the two paths, as in actual_cover_inverse_far_class. -/
theorem actual_periodic_lift_same_flower_class {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ}
    {P : ι→ℂ→ℂ} {hh : ι→ℝ} (H : Sys Y N P hh) (b : Arc P hh)
    {h k : ℝ} {J K : Set ℝ} {R : ℂ→ℂ} (j : ℤ)
    (α α' : ProperIdealPath k 0 k J K)
    (β β' : ProperIdealPath h 0 h univ univ)
    (hβ : ∀ t∈Ioo (0:I) 1,β.path t=R (α.path t+j))
    (hβ' : ∀ t∈Ioo (0:I) 1,β'.path t=R (α'.path t+j))
    (hR : ∀ x∈K,∃ y∈b.J,Tendsto R (𝓝[S k] (((x+(j:ℝ):ℝ):ℂ)+k*Complex.I))
      (𝓝 ((y:ℂ)+h*Complex.I))) :
    ∃ γ γ' : ProperIdealPath h 0 h univ b.J,γ.path=β.path∧γ'.path=β'.path∧
      ∃ M : C(I×I,ℂ),
        (∀ t,M (0,t)=β.path t)∧(∀ t,M (1,t)=β'.path t)∧
        (∀ s,∀ t∈Ioo (0:I) 1,M (s,t)∈S h)∧
        (∀ s,(M (s,0)).im=0)∧
        ∀ s,(M (s,1)).re∈b.J∧(M (s,1)).im=h := by
  obtain ⟨γ,hγ⟩ := actual_proper_lift_marked_far α β j hβ hR
  obtain ⟨γ',hγ'⟩ := actual_proper_lift_marked_far α' β' j hβ' hR
  obtain ⟨M,hM0,hM1,hMi,hMl,hMr⟩ :=
    proper_ideal_slide_homotopy convex_univ (actual_arc_far_interval_convex H b) γ γ'
  exact ⟨γ,γ',hγ,hγ',M,fun t=>by rw [hM0 t,hγ],
    fun t=>by rw [hM1 t,hγ'],hMi,fun s=>(hMl s).2,hMr⟩

end GeneralMultibrot.CanonicalFullContinuum
