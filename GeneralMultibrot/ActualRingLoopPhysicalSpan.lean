/- Genuine winding witnesses imply the physical loop span and a
literal crossing of the segment toward a nearby exterior mark. No
assumed Jordan curve regularity or local connectivity of the hole. -/
module
public import GeneralMultibrot.CanonicalWinding
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalWinding
namespace GeneralMultibrot.ActualCircleEnergySeparation
set_option maxHeartbeats 1500000

theorem actual_loop_crosses_wind_segment {γ:ℝ→ℂ}(hγ:ContinuousOn γ (Icc 0 1))
    (h01:γ 0=γ 1){a b:ℂ}(hWind:wind γ a≠wind γ b):
    ∃x∈Icc (0:ℝ) 1,∃s∈Icc (0:ℝ) 1,γ x=a+(s:ℂ)*(b-a):=by
  by_contra! H
  let S: Set ℂ:=(fun s:ℝ=>a+(s:ℂ)*(b-a)) '' Icc (0:ℝ) 1
  have hS:IsPreconnected S:=isPreconnected_Icc.image _ (by fun_prop)
  have ha:a∈S:=⟨0,⟨le_rfl,zero_le_one⟩,by simp⟩
  have hb:b∈S:=⟨1,⟨zero_le_one,le_rfl⟩,by simp⟩
  apply hWind
  apply wind_const hγ h01 hS _ ha hb
  rintro q ⟨s,hs,rfl⟩ x hx
  exact H x hx s hs

theorem actual_loop_crosses_any_ray {γ:ℝ→ℂ}(hγ:ContinuousOn γ (Icc 0 1))
    (h01:γ 0=γ 1){a v:ℂ}(hv:v≠0)(hWind:wind γ a≠0):
    ∃x∈Icc (0:ℝ) 1,∃s:ℝ,0≤s∧γ x=a+(s:ℂ)*v:=by
  have hC:IsCompact (γ '' Icc (0:ℝ) 1):=isCompact_Icc.image_of_continuousOn hγ
  obtain ⟨M,hM⟩:=hC.isBounded.exists_norm_le
  have hvN:0<‖v‖:=norm_pos_iff.2 hv
  let R:ℝ:=(max 0 M+‖a‖+1)/‖v‖
  have hR:0<R:=by dsimp[R];positivity
  let b:ℂ:=a+(R:ℂ)*v
  have hfar:∀x∈Icc (0:ℝ) 1,‖γ x‖<‖b‖:=by
    intro x hx
    have H:=hM (γ x) (mem_image_of_mem _ hx)
    have hT:=norm_sub_le b a
    have he:‖b-a‖=R*‖v‖:=by
      dsimp[b];rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le]
    rw [he] at hT
    have hRmul:R*‖v‖=max 0 M+‖a‖+1:=by dsimp[R];field_simp [hvN.ne']
    rw [hRmul] at hT
    linarith [le_max_right 0 M]
  have hb:wind γ b=0:=wind_far hγ h01 hfar
  have hne:wind γ a≠wind γ b:=by rwa [hb]
  obtain ⟨x,hx,t,ht,he⟩:=actual_loop_crosses_wind_segment hγ h01 hne
  refine ⟨x,hx,t*R,mul_nonneg ht.1 hR.le,?_⟩
  rw [he]
  dsimp[b];push_cast;ring

theorem actual_loop_wind_span {γ:ℝ→ℂ}(hγ:ContinuousOn γ (Icc 0 1))
    (h01:γ 0=γ 1){a b:ℂ}(hab:a≠b)(ha:wind γ a≠0)(hb:wind γ b≠0):
    ∃x∈Icc (0:ℝ) 1,∃y∈Icc (0:ℝ) 1,dist a b≤dist (γ x) (γ y):=by
  obtain ⟨x,hx,s,hs,hxE⟩:=actual_loop_crosses_any_ray hγ h01 (sub_ne_zero.2 hab) ha
  obtain ⟨y,hy,t,ht,hyE⟩:=actual_loop_crosses_any_ray hγ h01 (sub_ne_zero.2 hab.symm) hb
  refine ⟨x,hx,y,hy,?_⟩
  rw [dist_eq_norm,dist_eq_norm,hxE,hyE,
    show a+(s:ℂ)*(a-b)-(b+(t:ℂ)*(b-a))=((1+s+t:ℝ):ℂ)*(a-b) by push_cast;ring,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith :0≤1+s+t)]
  exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)

end GeneralMultibrot.ActualCircleEnergySeparation
