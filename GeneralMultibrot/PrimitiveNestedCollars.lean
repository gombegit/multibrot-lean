/-
SPDX-License-Identifier: Apache-2.0
Nested actual disk collars have exactly the same lifted end-component
labels in the universal cover. If two points of a smaller round collar
are joined in the larger lifted collar, a genuine radial clamp homotopy
fixing the endpoints produces a path entirely in the smaller collar.
No assertion about global local connectivity of an unknown Julia set enters.
-/
module
public import GeneralMultibrot.PrimitiveHomotopyLiftEnds

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot.PrimitiveHomotopyLiftEnds

namespace GeneralMultibrot.PrimitiveNestedCollars
noncomputable section
set_option maxHeartbeats 5000000

abbrev I := unitInterval

def shell (e : ℂ≃ₜℂ) (r : ℝ) : Set ℂ := {z|1<‖e.symm z‖∧‖e.symm z‖<r}

theorem shell_open (e : ℂ≃ₜℂ) (r : ℝ) : IsOpen (shell e r) :=
  (isOpen_lt continuous_const (continuous_norm.comp e.symm.continuous)).inter
    (isOpen_lt (continuous_norm.comp e.symm.continuous) continuous_const)

theorem shell_mono (e : ℂ≃ₜℂ) {r R : ℝ} (h : r≤R) : shell e r⊆shell e R :=
  fun z hz=>⟨hz.1,hz.2.trans_le h⟩

/-- The lift of a continuous constant physical path is constant. -/
theorem constant_projection_lift {D : Set ℂ} {P : ℂ→↥(Dᶜ)} (hP : IsCoveringMap P)
    {g : ℝ→ℂ} (hg : Continuous g) (hp : ∀ s,P (g s)=P (g 0)) : ∀ s,g s=g 0 := by
  let f : C(ℝ,↥(Dᶜ)) := ⟨fun _=>P (g 0),continuous_const⟩
  let G : C(ℝ,ℂ) := ⟨g,hg⟩
  let C : C(ℝ,ℂ) := ⟨fun _=>g 0,continuous_const⟩
  obtain ⟨L,hL,hLu⟩ := hP.existsUnique_continuousMap_lifts f 0 (g 0) rfl
  have hGL : G=L := hLu _ ⟨rfl,funext hp⟩
  have hCL : C=L := hLu _ ⟨rfl,rfl⟩
  exact fun s=>congrArg (fun k : C(ℝ,ℂ)=>k s) (hGL.trans hCL.symm)

/-- Equivalent connectivity of genuine nested lifted open disk collars.
The direction from large to small is nontrivial and is proved by lifting
actual endpoint-fixed radial deformation in the physical annulus. -/
theorem actual_nested_collar_joined {D : Set ℂ} {P : ℂ→↥(Dᶜ)} (hP : IsCoveringMap P)
    (e : ℂ≃ₜℂ) {r R : ℝ} (hrR : r≤R) (hShell : shell e R⊆Dᶜ)
    {x y : ℂ} (hx : (P x:ℂ)∈shell e r) (hy : (P y:ℂ)∈shell e r)
    (hJoin : JoinedIn ((fun z=>(P z:ℂ)) ⁻¹' shell e R) x y) :
    JoinedIn ((fun z=>(P z:ℂ)) ⁻¹' shell e r) x y := by
  let a := hJoin.somePath
  have hA (t : I) : (P (a t):ℂ)∈shell e R := hJoin.somePath_mem t
  let w : C(I,ℂ) := ⟨fun t=>e.symm (P (a t):ℂ),e.symm.continuous.comp ((continuous_subtype_val.comp hP.continuous).comp a.continuous)⟩
  have hw (t : I) : 1<‖w t‖∧‖w t‖<R := hA t
  have hw0 : ‖w 0‖<r := by change ‖e.symm (P (a 0):ℂ)‖<r;rw [a.source];exact hx.2
  have hw1 : ‖w 1‖<r := by change ‖e.symm (P (a 1):ℂ)‖<r;rw [a.target];exact hy.2
  let ρ := (max ‖w 0‖ ‖w 1‖+r)/2
  have hmax : max ‖w 0‖ ‖w 1‖<r := max_lt hw0 hw1
  have hρ1 : 1<ρ := by dsimp [ρ];linarith [(hw 0).1,hw0,le_max_left ‖w 0‖ ‖w 1‖]
  have hρr : ρ<r := by dsimp [ρ];linarith
  have hw0ρ : ‖w 0‖≤ρ := by dsimp [ρ];linarith [le_max_left ‖w 0‖ ‖w 1‖]
  have hw1ρ : ‖w 1‖≤ρ := by dsimp [ρ];linarith [le_max_right ‖w 0‖ ‖w 1‖]
  let k : I×I→ℝ := fun z=>1-(z.1:ℝ)+(z.1:ℝ)*(min ‖w z.2‖ ρ/‖w z.2‖)
  have hk : Continuous k := (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
    ((continuous_subtype_val.comp continuous_fst).mul
      (((continuous_norm.comp (w.continuous.comp continuous_snd)).min continuous_const).div
        (continuous_norm.comp (w.continuous.comp continuous_snd)) (fun z=>ne_of_gt (zero_lt_one.trans (hw z.2).1))))
  let G : C(I×I,ℂ) := ⟨fun z=>e ((k z:ℂ)*w z.2),e.continuous.comp ((continuous_ofReal.comp hk).mul (w.continuous.comp continuous_snd))⟩
  have hNorm (s t : I) : ‖e.symm (G (s,t))‖=(1-(s:ℝ))*‖w t‖+(s:ℝ)*min ‖w t‖ ρ := by
    change ‖e.symm (e ((k (s,t):ℂ)*w t))‖=_
    rw [e.symm_apply_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hK : 0≤k (s,t) := add_nonneg (sub_nonneg.2 s.property.2)
      (mul_nonneg s.property.1 (div_nonneg ((lt_min (hw t).1 hρ1).le.trans' zero_le_one) (norm_nonneg _)))
    rw [abs_of_nonneg hK]
    change (1-(s:ℝ)+(s:ℝ)*(min ‖w t‖ ρ/‖w t‖))*‖w t‖=_
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ (ne_of_gt (zero_lt_one.trans (hw t).1))]
  have hGMem (s t : I) : G (s,t)∈shell e R := by
    change 1<‖e.symm (G (s,t))‖∧‖e.symm (G (s,t))‖<R
    rw [hNorm]
    have hn : 1<min ‖w t‖ ρ := lt_min (hw t).1 hρ1
    have hnr : min ‖w t‖ ρ<R := (min_le_left _ _).trans_lt (hw t).2
    by_cases hs : (s:ℝ)=0
    · simp [hs,hw t]
    · have hspos : 0<(s:ℝ) := lt_of_le_of_ne s.property.1 (Ne.symm hs)
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 s.property.2) (sub_nonneg.2 (hw t).1.le),
        mul_pos hspos (sub_pos.2 hn),mul_nonneg (sub_nonneg.2 s.property.2) (sub_nonneg.2 (hw t).2.le),mul_pos hspos (sub_pos.2 hnr)]
  have hGSmall (t : I) : G (1,t)∈shell e r := by
    change 1<‖e.symm (G (1,t))‖∧‖e.symm (G (1,t))‖<r
    rw [hNorm]
    simpa only [show ((1:I):ℝ)=1 from rfl,sub_self,zero_mul,one_mul,zero_add] using
      (show 1<min ‖w t‖ ρ∧min ‖w t‖ ρ<r from ⟨lt_min (hw t).1 hρ1,(min_le_right _ _).trans_lt hρr⟩)
  have hG0 (t : I) : G (0,t)=(P (a t):ℂ) := by
    change e ((k (0,t):ℂ)*e.symm (P (a t):ℂ))=_
    have hk0 : k (0,t)=1 := by simp [k]
    rw [hk0,Complex.ofReal_one,one_mul,e.apply_symm_apply]
  have hGx (s : I) : G (s,0)=(P x:ℂ) := by
    have hk1 : k (s,0)=1 := by
      simp [k,min_eq_left hw0ρ,div_self (ne_of_gt (zero_lt_one.trans (hw 0).1))]
    change e ((k (s,0):ℂ)*e.symm (P (a 0):ℂ))=_
    rw [hk1,Complex.ofReal_one,one_mul,e.apply_symm_apply,a.source]
  have hGy (s : I) : G (s,1)=(P y:ℂ) := by
    have hk1 : k (s,1)=1 := by
      simp [k,min_eq_left hw1ρ,div_self (ne_of_gt (zero_lt_one.trans (hw 1).1))]
    change e ((k (s,1):ℂ)*e.symm (P (a 1):ℂ))=_
    rw [hk1,Complex.ofReal_one,one_mul,e.apply_symm_apply,a.target]
  let F : ℝ×ℝ→ℂ := fun z=>G (clampS z.1,clampS z.2)
  have hFc : Continuous F := G.continuous.comp ((clampS_cont.comp continuous_fst).prodMk (clampS_cont.comp continuous_snd))
  have hFo (z : ℝ×ℝ) : F z∉D := hShell (hGMem _ _)
  let a₀ : ℝ→ℂ := fun t=>a (clampS t)
  have ha₀ : Continuous a₀ := a.continuous.comp clampS_cont
  have haP (t : ℝ) : (P (a₀ t):ℂ)=F (0,t) := by change (P (a (clampS t)):ℂ)=G (clampS 0,clampS t);rw [clampS_zero,hG0]
  obtain ⟨L,hL,hLP,hL0⟩ := actual_lift_family hP hFc hFo ha₀ haP
  have hxLift (s : ℝ) : L (s,0)=x := by
    have hc : Continuous (fun s : ℝ=>L (s,0)) := hL.comp (continuous_id.prodMk continuous_const)
    have hL00 : L (0,0)=x := by rw [hL0];change a (clampS 0)=x;rw [clampS_zero,a.source]
    have hs (s : ℝ) : P (L (s,0))=P (L (0,0)) := by
      apply Subtype.ext
      rw [hLP,hL00]
      change G (clampS s,clampS 0)=(P x:ℂ)
      rw [clampS_zero,hGx]
    exact (constant_projection_lift hP hc hs s).trans hL00
  have hyLift (s : ℝ) : L (s,1)=y := by
    have hc : Continuous (fun s : ℝ=>L (s,1)) := hL.comp (continuous_id.prodMk continuous_const)
    have hL01 : L (0,1)=y := by rw [hL0];change a (clampS 1)=y;rw [clampS_one,a.target]
    have hs (s : ℝ) : P (L (s,1))=P (L (0,1)) := by
      apply Subtype.ext
      rw [hLP,hL01]
      change G (clampS s,clampS 1)=(P y:ℂ)
      rw [clampS_one,hGy]
    exact (constant_projection_lift hP hc hs s).trans hL01
  let b : Path x y := ⟨⟨fun t=>L (1,(t:ℝ)),hL.comp (continuous_const.prodMk continuous_subtype_val)⟩,hxLift 1,hyLift 1⟩
  refine ⟨b,fun t=>?_⟩
  change (P (L (1,(t:ℝ))):ℂ)∈shell e r
  rw [hLP]
  change G (clampS 1,clampS (t:ℝ))∈shell e r
  have ht : clampS (t:ℝ)=t := projIcc_of_mem _ t.property
  rw [clampS_one,ht]
  exact hGSmall t

end
end GeneralMultibrot.PrimitiveNestedCollars
