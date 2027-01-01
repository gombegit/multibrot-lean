/- Genuine finite chains of physical holomorphic-motion time maps.
Every step propagates the entire marked homotopy class and its actual
relative polygonal length. No new metric approximation is assumed. -/
module
public import GeneralMultibrot.MotionPhysicalPolygon
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal unitInterval
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1400000

theorem actual_motion_short_transfer :
    ∃ C:ℝ,1≤C ∧ ∀ (M:GeneralMultibrot.Slod.Motion)(E:Set ℂ),
      E.Finite→E.Nonempty→∀ s:ℂ,‖s‖≤1/2→∀ x y:ℂ,∀ γ:Path x y,∀ ℓ:ℝ,0≤ℓ→
      Short Eᶜ (ed E) γ ℓ→
      Short (M.H s '' E)ᶜ (ed (M.H s '' E)) (γ.map (M.H s).continuous) (C*(1+ℓ)):=by
  obtain ⟨C,hC,hTransfer⟩:=actual_motion_polygon_transfer
  refine ⟨C,hC,?_⟩
  intro M E hEf hE s hs x y γ ℓ hℓ h
  obtain ⟨γ',hLip,hHom,hLen⟩:=h
  let H:=M.H s
  have hAvoid:∀ t,γ' t∉E:=fun t=>hHom.right t
  have hS:=hTransfer M E hEf hE s hs x y γ' hLip hAvoid ℓ hℓ hLen
  have hMap:MapsTo H Eᶜ (H '' E)ᶜ:=by
    intro z hz he
    obtain ⟨w,hw,hwe⟩:=he
    exact hz (H.injective hwe ▸ hw)
  have hImage:HomIn (H '' E)ᶜ (γ.map H.continuous) (γ'.map H.continuous):=
    hHom.image H.continuous.continuousOn hMap (fun _=>rfl) (fun _=>rfl)
  exact hS.congr hImage

structure MotionStep where
  M:GeneralMultibrot.Slod.Motion
  s:ℂ
  hs:‖s‖≤1/2

noncomputable def MotionStep.map (a:MotionStep):ℂ≃ₜℂ:=a.M.H a.s

noncomputable def composedMotion : List MotionStep → ℂ≃ₜℂ
  | [] => Homeomorph.refl ℂ
  | a::l => a.map.trans (composedMotion l)

theorem actual_short_motion_chain :
    ∃ K:ℝ,2≤K ∧ ∀ (l:List MotionStep)(E:Set ℂ),E.Finite→E.Nonempty→
      ∀ x y:ℂ,∀ γ:Path x y,∀ ℓ:ℝ,0≤ℓ→Short Eᶜ (ed E) γ ℓ→
      Short (composedMotion l '' E)ᶜ (ed (composedMotion l '' E))
        (γ.map (composedMotion l).continuous) (K^l.length*(1+ℓ)):=by
  obtain ⟨C,hC,hPass⟩:=actual_motion_short_transfer
  let K:=C+1
  have hK:2≤K:=by dsimp [K];linarith
  refine ⟨K,hK,?_⟩
  intro l
  induction l with
  | nil =>
    intro E hEf hE x y γ ℓ hℓ h
    change Short (id '' E)ᶜ (ed (id '' E)) (γ.map continuous_id) (K^0*(1+ℓ))
    rw [Set.image_id,Path.map_id,pow_zero,one_mul]
    exact h.mono (show ℓ≤1+ℓ by linarith)
  | cons a l ih =>
    intro E hEf hE x y γ ℓ hℓ h
    let H:=a.map
    have hFirst:Short (H '' E)ᶜ (ed (H '' E)) (γ.map H.continuous) (C*(1+ℓ)):=
      hPass a.M E hEf hE a.s a.hs x y γ ℓ hℓ h
    have hRest:=ih (H '' E) (hEf.image H) (hE.image H) (H x) (H y) (γ.map H.continuous)
      (C*(1+ℓ)) (by positivity) hFirst
    have hCost:K^l.length*(1+C*(1+ℓ))≤K^(l.length+1)*(1+ℓ):=by
      rw [pow_succ,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp [K];nlinarith
    have hOut:=hRest.mono hCost
    have hEq:(a.map.trans (composedMotion l)) '' E=(composedMotion l) '' (H '' E):=by
      rw [←Set.image_comp]
      rfl
    change Short ((a.map.trans (composedMotion l)) '' E)ᶜ (ed ((a.map.trans (composedMotion l)) '' E))
      (γ.map (a.map.trans (composedMotion l)).continuous) (K^(l.length+1)*(1+ℓ))
    rw [hEq]
    rw [Path.map_map] at hOut
    exact hOut

end GeneralMultibrot.ActualMotionQuasisymmetry
