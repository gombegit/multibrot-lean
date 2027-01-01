/- Genuine re-centered disk motions and exact dyadic radial step chain.
Every compositional time map is the original physical motion, not
an arbitrary motion with only matching endpoints. -/
module
public import GeneralMultibrot.MotionPolygonChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.Slod
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1600000

/-- Recenter the actual motion at a real point a, restrict to its
remaining parameter disk of radius 1-a, and preserve the exact
original time maps. -/
def radialRecentering (M:Motion) (a:ℝ) (ha:0≤a) (ha1:a<1):Motion where
  H:=fun s=>(M.H a).symm.trans (M.H ((a:ℂ)+(1-(a:ℂ))*s))
  start:=fun z=>by simp
  hol:=fun z=>by
    have hMaps:MapsTo (fun s:ℂ=>(a:ℂ)+(1-(a:ℂ))*s) (ball 0 1) (ball 0 1):=by
      intro s hs
      have hs':‖s‖<1:=mem_ball_zero_iff.1 hs
      have hNorm:‖(a:ℂ)+(1-(a:ℂ))*s‖≤a+(1-a)*‖s‖:=by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha,
          show (1-(a:ℂ))=((1-a:ℝ):ℂ) from by push_cast;ring,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
      exact mem_ball_zero_iff.2 (hNorm.trans_lt (by nlinarith))
    exact (M.hol ((M.H a).symm z)).comp (by fun_prop) hMaps
  cont:=by
    have hMaps:MapsTo (fun p : (ℂ × ℂ) =>((a:ℂ)+(1-(a:ℂ))*p.1,(M.H a).symm p.2)) (ball 0 1 ×ˢ univ) (ball 0 1 ×ˢ univ):=by
      intro p hp
      have hp':‖p.1‖<1:=mem_ball_zero_iff.1 hp.1
      refine ⟨mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_),mem_univ _⟩
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha,
        show (1-(a:ℂ))=((1-a:ℝ):ℂ) from by push_cast;ring,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
      nlinarith
    exact M.cont.comp (by fun_prop) hMaps
  cont_symm:=by
    have hMaps:MapsTo (fun p : (ℂ × ℂ) =>((a:ℂ)+(1-(a:ℂ))*p.1,p.2)) (ball 0 1 ×ˢ univ) (ball 0 1 ×ˢ univ):=by
      intro p hp
      have hp':‖p.1‖<1:=mem_ball_zero_iff.1 hp.1
      refine ⟨mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_),mem_univ _⟩
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha,
        show (1-(a:ℂ))=((1-a:ℝ):ℂ) from by push_cast;ring,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
      nlinarith
    exact (M.H a).continuous.comp_continuousOn (M.cont_symm.comp (by fun_prop) hMaps)

/-- Each half-distance step is an actual normalized time map. -/
theorem actual_radial_motion_step (M:Motion) {a b:ℝ}(ha:0≤a)(hab:a≤b)
    (ha1:a<1)(hStep:b-a≤(1-a)/2):
    ∃ P:MotionStep,P.map=(M.H a).symm.trans (M.H b):=by
  let t:ℝ:=(b-a)/(1-a)
  have ht0:0≤t:=div_nonneg (sub_nonneg.2 hab) (by linarith)
  have ht1:t≤1/2:=by dsimp [t];rw [div_le_iff₀ (by linarith)];linarith
  let M':=radialRecentering M a ha ha1
  let P:MotionStep:=⟨M',(t:ℂ),by rw [Complex.norm_real,Real.norm_of_nonneg ht0];exact ht1⟩
  have he:(a:ℂ)+(1-(a:ℂ))*(t:ℂ)=(b:ℂ):=by
    dsimp [t];push_cast
    have hNe:(1-(a:ℂ))≠0:=by exact_mod_cast (show 1-a≠0 by linarith)
    field_simp
    ring
  exact ⟨P,by dsimp [P,MotionStep.map,M',radialRecentering];rw [he]⟩

def radialGrid (r:ℝ)(j:ℕ):ℝ:=min r (1-((2:ℝ)^j)⁻¹)
lemma radialGrid_zero {r:ℝ}(hr:0≤r):radialGrid r 0=0:=by simp [radialGrid,min_eq_right hr]
lemma radialGrid_nonneg {r:ℝ}(hr:0≤r)(j:ℕ):0≤radialGrid r j:=by
  apply le_min hr
  have h:=one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n:=j)
  have hh:((2:ℝ)^j)⁻¹≤1:=inv_le_one_of_one_le₀ h
  linarith
lemma radialGrid_lt {r:ℝ}(hr:r<1)(j:ℕ):radialGrid r j<1:=(min_le_left _ _).trans_lt hr
lemma radialGrid_mono {r:ℝ}(j:ℕ):radialGrid r j≤radialGrid r (j+1):=by
  unfold radialGrid
  apply min_le_min_left
  rw [pow_succ,mul_inv_rev]
  have hp:0<((2:ℝ)^j)⁻¹:=by positivity
  norm_num
  linarith
lemma radialGrid_step {r:ℝ}(hr:r<1)(j:ℕ):
    radialGrid r (j+1)-radialGrid r j≤(1-radialGrid r j)/2:=by
  unfold radialGrid
  by_cases h:r≤1-((2:ℝ)^j)⁻¹
  · rw [min_eq_left h]
    have hNext:min r (1-((2:ℝ)^(j+1))⁻¹)≤r:=min_le_left _ _
    linarith
  · rw [min_eq_right (le_of_not_ge h)]
    calc _≤(1-((2:ℝ)^(j+1))⁻¹)-(1-((2:ℝ)^j)⁻¹):=sub_le_sub_right (min_le_right _ _) _
      _=(1-(1-((2:ℝ)^j)⁻¹))/2:=by rw [pow_succ,mul_inv_rev];norm_num;ring

/-- A finite sequence of actual half-radius time steps is exactly
the full original time map from a dyadic radial grid mark to another. -/
theorem actual_radial_motion_chain (M:Motion){r:ℝ}(hr:0≤r)(hr1:r<1)(j m:ℕ):
    ∃ steps:List MotionStep,steps.length=m∧composedMotion steps=
      (M.H (radialGrid r j)).symm.trans (M.H (radialGrid r (j+m))):=by
  induction m generalizing j with
  | zero=>exact ⟨[],rfl,Homeomorph.ext (fun v=>by simp [composedMotion])⟩
  | succ m ih=>
    obtain ⟨P,hP⟩:=actual_radial_motion_step M (radialGrid_nonneg hr j) (radialGrid_mono j) (radialGrid_lt hr1 j)
      (radialGrid_step hr1 j)
    obtain ⟨l,hl,hlEq⟩:=ih (j+1)
    refine ⟨P::l,by simp [hl],?_⟩
    rw [composedMotion,hP,hlEq]
    apply Homeomorph.ext
    intro v
    simp only [Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
    rw [show j+1+m=j+(m+1) by omega]

/-- Entire actual radial time map and its relative path cost, using
only m real physical half-radius steps. -/
theorem actual_radial_motion_path_cost :
    ∃K:ℝ,2≤K∧∀(M:Motion)(r:ℝ),0≤r → r<1 → ∀m:ℕ,
      r≤1-((2:ℝ)^m)⁻¹→∀E:Set ℂ,E.Finite→E.Nonempty→
      ∀x y:ℂ,∀γ:Path x y,∀ℓ:ℝ,0≤ℓ→Short Eᶜ (ed E) γ ℓ→
      Short (M.H r '' E)ᶜ (ed (M.H r '' E)) (γ.map (M.H r).continuous) (K^m*(1+ℓ)):=by
  obtain ⟨K,hK,hCost⟩:=actual_short_motion_chain
  refine ⟨K,hK,?_⟩
  intro M r hr hr1 m hm E hEf hEn x y γ ℓ hℓ hγ
  obtain ⟨steps,hN,hEq⟩:=actual_radial_motion_chain M hr hr1 0 m
  have he:composedMotion steps=M.H r:=by
    rw [hEq,radialGrid_zero hr,zero_add,radialGrid,min_eq_left hm]
    apply Homeomorph.ext
    intro z
    have hz:(M.H (0:ℂ)).symm z=z:=by rw [Homeomorph.symm_apply_eq,M.start]
    simp [hz]
  have h:=hCost steps E hEf hEn x y γ ℓ hℓ hγ
  rwa [he,hN] at h

end GeneralMultibrot.ActualMotionQuasisymmetry
