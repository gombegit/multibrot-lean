/- Actual physical path-family transport (both directions) in
a finite-puncture plane. Endpoint marks are transported by the same
true holomorphic motion as all punctures. -/
module
public import GeneralMultibrot.ActualMotionCore106
public import GeneralMultibrot.MotionPolygonChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal unitInterval
open GeneralMultibrot.Slod
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1700000

theorem actual_motion_family_short :
    ∃ C:ℝ,1≤C∧∀ (M:Motion)(E:Set ℂ),E.Finite→E.Nonempty→
      ∀ m:unitInterval→ℂ,Continuous m→m 0=0→(∀ a,‖m a‖<1)→‖m 1‖≤1/2→
      ∀ (F:unitInterval × unitInterval→ℂ),Continuous F→
      ∀ x y:ℂ,(∀ a,F (a,0)=M.H (m a) x)→(∀ a,F (a,1)=M.H (m a) y)→
      (∀ a t,F (a,t)∉M.H (m a) '' E)→
      ∀ ℓ:ℝ,0≤ℓ→
      (Cls Eᶜ (ed E) (fun t=>F (0,t)) ℓ→
        Cls (M.H (m 1) '' E)ᶜ (ed (M.H (m 1) '' E)) (fun t=>F (1,t)) (C*(1+ℓ)))∧
      (Cls (M.H (m 1) '' E)ᶜ (ed (M.H (m 1) '' E)) (fun t=>F (1,t)) ℓ→
        Cls Eᶜ (ed E) (fun t=>F (0,t)) (C*(1+ℓ))) := by
  obtain ⟨C,hC,hTr⟩:=actual_motion_short_transfer
  refine ⟨C,hC,?_⟩
  intro M E hEf hEn m hm hm0 hmD hm1 F hF x y hFx hFy hAvoid ℓ hℓ
  let s:=m 1
  let H:=M.H s
  have H0:M.H (m 0)=Homeomorph.refl ℂ:=by
    rw [hm0];exact Homeomorph.ext M.start
  let γ₀:Path x y:=⟨⟨fun t=>F (0,t),hF.comp (by fun_prop)⟩,by change F (0,0)=x;rw [hFx,H0];rfl,by change F (0,1)=y;rw [hFy,H0];rfl⟩
  let γ₁:Path (H x) (H y):=⟨⟨fun t=>F (1,t),hF.comp (by fun_prop)⟩,hFx 1,hFy 1⟩
  let G:unitInterval × unitInterval→ℂ:=fun p=>H ((M.H (m p.1)).symm (F p))
  have hGc:Continuous G:=by
    have hC₀:Continuous (fun p:unitInterval × unitInterval=>(m p.1,F p)):=(hm.comp continuous_fst).prodMk hF
    have hMaps:MapsTo (fun p:unitInterval × unitInterval=>(m p.1,F p)) univ (ball 0 1 ×ˢ univ):=
      fun p _=>⟨mem_ball_zero_iff.2 (hmD p.1),mem_univ _⟩
    exact H.continuous.comp (M.cont_symm.comp_continuous hC₀ (fun p=>hMaps (mem_univ p)))
  have hHom:HomIn (H '' E)ᶜ (γ₀.map H.continuous) γ₁:=by
    apply HomIn.of_family G hGc
    · intro t
      change H ((M.H (m 0)).symm (F (0,t)))=H (F (0,t))
      rw [H0];rfl
    · intro t
      dsimp [G,γ₁,H,s];simp
    · intro a
      dsimp [G];rw [hFx,Homeomorph.symm_apply_apply]
    · intro a
      dsimp [G];rw [hFy,Homeomorph.symm_apply_apply]
    · intro p h
      have hE:(M.H (m p.1)).symm (F p)∈E:=H.injective.mem_set_image.1 h
      exact hAvoid p.1 p.2 ⟨_,hE,Homeomorph.apply_symm_apply _ _⟩
  have he0:Cls Eᶜ (ed E) (fun t=>F (0,t)) ℓ↔Short Eᶜ (ed E) γ₀ ℓ:=cls_iff γ₀ fun _=>rfl
  have he1:Cls (H '' E)ᶜ (ed (H '' E)) (fun t=>F (1,t)) ℓ↔Short (H '' E)ᶜ (ed (H '' E)) γ₁ ℓ:=cls_iff γ₁ fun _=>rfl
  constructor
  · intro h
    have h1:=hTr M E hEf hEn s hm1 x y γ₀ ℓ hℓ (he0.1 h)
    exact (cls_iff γ₁ (fun _=>rfl)).2 (h1.congr hHom.symm)
  · intro h
    have hs:‖s‖<1:=hm1.trans_lt (by norm_num)
    let N:=diskRecentering M s hs
    have hN:N.H (-s)=H.symm:=diskRecentering_back M s hs
    have hneg:‖-s‖≤1/2:=by simpa using hm1
    have h1:=hTr N (H '' E) (hEf.image _) (hEn.image _) (-s) hneg _ _ γ₁ ℓ hℓ (he1.1 h)
    rw [hN,←image_comp] at h1
    have hEq:H.symm ∘ H=id:=by funext a;simp
    rw [hEq,image_id] at h1
    let β:Path x y:=(γ₁.map H.symm.continuous).cast (H.symm_apply_apply x).symm (H.symm_apply_apply y).symm
    have hβ:Short Eᶜ (ed E) β (C*(1+ℓ)):=by
      dsimp only [β]
      exact (short_cast _ _ _).2 h1
    have hMap:MapsTo H.symm (H '' E)ᶜ Eᶜ:=by intro a ha hb;exact ha ⟨_,hb,H.apply_symm_apply a⟩
    have hHom':HomIn Eᶜ γ₀ β:=hHom.image H.symm.continuous.continuousOn hMap (fun t=>by
        simp [Path.map_coe]) (fun t=>rfl)
    exact (cls_iff γ₀ (fun _=>rfl)).2 (hβ.congr hHom')

end GeneralMultibrot.ActualMotionQuasisymmetry
