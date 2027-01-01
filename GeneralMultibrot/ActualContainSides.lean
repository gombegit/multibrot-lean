/- Actual winding preservation under finite chains of bona fide holomorphic motions. The closed side of the actual cap curve transports exactly, and is contained in the physical compact full cap; no arbitrary Jordan lower bound or local connectivity input. -/
module
public import GeneralMultibrot.ActualContainLoopChain
public import GeneralMultibrot.ActualContainDetours
public import GeneralMultibrot.UnboundedJordanIndex
public import GeneralMultibrot.ActualJordanRingHeight
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
namespace GeneralMultibrot.ActualContain
open GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.Slod
open GeneralMultibrot.ActualContainLoopMotion
open GeneralMultibrot.UnboundedJordanIndex
set_option maxHeartbeats 3500000

lemma wind_translate_zero {J:ℝ→ℂ}{q:ℂ}(hc:ContinuousOn J (Icc 0 1))
    (hq:∀t∈Icc (0:ℝ) 1,J t≠q):wind (fun t=>J t-q) 0=wind J q:=by
  obtain ⟨L,hL,hLe⟩:=exists_log_path hc hq
  have e1:=wind_eq hL hLe
  have e2:=wind_eq (J:=fun t=>J t-q) (q:=0) hL (fun t ht=>by simpa using hLe t ht)
  exact mul_left_cancel₀ two_pi_I_ne_zero (e2.symm.trans e1)

/-- Winding is preserved exactly because each actual time map is joined
by its genuine continuous motion to the identity. -/
theorem actual_motion_wind (M:Motion){s:ℂ}(hs:‖s‖≤1/2){J:ℝ→ℂ}{z:ℂ}
    (hJ:ContinuousOn J (Icc 0 1))(h01:J 0=J 1)(hz:∀t∈Icc (0:ℝ) 1,J t≠z):
    wind (fun t=>M.H s (J t)) (M.H s z)=wind J z:=by
  let Sq:Set ℂ:=Icc (0:ℝ) 1 ×ℂ Icc 0 1
  let H:ℂ→ℂ:=fun w=>M.H ((w.re:ℂ)*s) (J w.im)-M.H ((w.re:ℂ)*s) z
  have hpar:∀w∈Sq,((w.re:ℂ)*s)∈ball (0:ℂ) 1:=by
    intro w hw
    rw [mem_ball_zero_iff,norm_mul,norm_real,Real.norm_of_nonneg hw.1.1]
    exact lt_of_le_of_lt (mul_le_mul hw.1.2 hs (norm_nonneg _) zero_le_one) (by norm_num)
  have him:MapsTo Complex.im Sq (Icc 0 1):=fun _ hw=>hw.2
  have hcont:ContinuousOn H Sq:=by
    apply ContinuousOn.sub
    · exact M.cont.comp ((by fun_prop:Continuous (fun w:ℂ=>(w.re:ℂ)*s)).continuousOn.prodMk
        (hJ.comp continuous_im.continuousOn him)) (fun w hw=>⟨hpar w hw,mem_univ _⟩)
    · exact M.cont.comp (by fun_prop:ContinuousOn (fun w:ℂ=>((w.re:ℂ)*s,z)) Sq)
        (fun w hw=>⟨hpar w hw,mem_univ _⟩)
  have hH:FreeHtpy ({0}:Set ℂ)ᶜ (fun t=>J t-z) (fun t=>M.H s (J t)-M.H s z):=by
    refine ⟨H,hcont,?_,?_,?_,?_⟩
    · intro w hw
      exact sub_ne_zero.2 (fun e=>hz _ hw.2 ((M.H ((w.re:ℂ)*s)).injective e))
    · intro t ht;simp [H,M.start]
    · intro t ht;simp [H]
    · intro t ht;simp [H,h01]
  have he:=hH.wind_eq (x:=0) (by simp)
  rw [wind_translate_zero hJ hz] at he
  have hJ':ContinuousOn (fun t=>M.H s (J t)) (Icc 0 1):=(M.H s).continuous.comp_continuousOn hJ
  have htr:=wind_translate_zero (J:=fun t=>M.H s (J t)) (q:=M.H s z) hJ' (fun t ht he=>hz t ht ((M.H s).injective he))
  exact htr.symm.trans he.symm

theorem actual_motion_chain_wind (M:ℕ→Motion)(s:ℕ→ℂ)(hs:∀n,‖s n‖≤1/2)
    {J:ℝ→ℂ}{z:ℂ}(hJ:ContinuousOn J (Icc 0 1))(h01:J 0=J 1)(hz:∀t∈Icc (0:ℝ) 1,J t≠z):
    ∀N:ℕ,wind (fun t=>totalMotion M s N (J t)) (totalMotion M s N z)=wind J z:=by
  intro N
  induction N with
  | zero=>rfl
  | succ N ih=>
    let H:=totalMotion M s N
    have he:=actual_motion_wind (M N) (hs N) (H.continuous.comp_continuousOn hJ) (congrArg H h01)
      (fun t ht he=>hz t ht (H.injective he))
    exact he.trans ih

/-- Exact bounded side transport; points on the curve are included as well. -/
theorem actual_motion_chain_side (M:ℕ→Motion)(s:ℕ→ℂ)(hs:∀n,‖s n‖≤1/2)(N:ℕ)
    {J:ℝ→ℂ}(hJ:ContinuousOn J (Icc 0 1))(h01:J 0=J 1):
    side (fun t=>totalMotion M s N (J t))=totalMotion M s N '' side J:=by
  let H:=totalMotion M s N
  ext q
  rcases H.surjective q with ⟨z,rfl⟩
  by_cases hz:z∈J '' Icc 0 1
  · obtain ⟨t,ht,rfl⟩:=hz
    exact iff_of_true (Or.inl ⟨t,ht,rfl⟩) ⟨J t,Or.inl ⟨t,ht,rfl⟩,rfl⟩
  · have havoid:∀t∈Icc (0:ℝ) 1,J t≠z:=fun t ht he=>hz ⟨t,ht,he⟩
    have havoid':H z∉(fun t=>H (J t)) '' Icc 0 1:=by
      rintro ⟨t,ht,he⟩;exact havoid t ht (H.injective he)
    change (H z∈(fun t=>H (J t)) '' Icc 0 1∨wind (fun t=>H (J t)) (H z)≠0)↔ H z∈H '' side J
    rw [or_iff_right havoid',actual_motion_chain_wind M s hs hJ h01 havoid N]
    constructor
    · intro hw;exact ⟨z,Or.inr hw,rfl⟩
    · rintro ⟨v,hv,hzv⟩
      have e:=H.injective hzv
      subst v
      exact hv.resolve_left hz

/-- Any physical curve on a compact full continuum has zero winding
outside that continuum. -/
theorem side_subset_full {P:Set ℂ}(hP:IsCompact P)(hPf:IsPreconnected Pᶜ){J:ℝ→ℂ}
    (hJ:ContinuousOn J (Icc 0 1))(h01:J 0=J 1)(hsub:J '' Icc 0 1⊆P):side J⊆P:=by
  intro z hz
  by_contra hzn
  have hB:Bornology.IsBounded P:=hP.isBounded
  obtain ⟨B,hB⟩:=hB.exists_norm_le
  let p:ℂ:=((|B|+1:ℝ):ℂ)
  have hp:‖p‖=|B|+1:=by rw [show p=((|B|+1:ℝ):ℂ) from rfl,norm_real,Real.norm_of_nonneg (by positivity)]
  have hpn:p∉P:=fun hm=>by have hh:=hB p hm;rw [hp] at hh;linarith [le_abs_self B]
  have hzero:wind J p=0:=wind_far hJ h01 (fun t ht=>by have hh:=hB (J t) (hsub ⟨t,ht,rfl⟩);rw [hp];linarith [le_abs_self B])
  have hzy:wind J z=wind J p:=wind_const hJ h01 hPf
    (fun q hq t ht he=>hq (he ▸ hsub ⟨t,ht,rfl⟩)) hzn hpn
  exact (hz.resolve_left (fun h=>hzn (hsub h))) (hzy.trans hzero)

/-- For the genuine open bounded physical cap, the center contour
has a nonzero winding about every interior mark. -/
theorem actual_cap_wind_nonzero {U:Set ℂ}(hUo:IsOpen U)(hUb:Bornology.IsBounded U)
    {J:ℝ→ℂ}(hJ:ContinuousOn J (Icc 0 1))(h01:J 0=J 1)(hi:InjOn J (Ico 0 1))
    (hFr:J '' Icc 0 1=frontier U){z:ℂ}(hz:z∈U):
    (∀t∈Icc (0:ℝ) 1,J t≠z)∧wind J z≠0:=by
  have hC:=TauCeti.isJordanCurve_image_Icc one_pos hJ h01 hi
  have hCJ : TauCeti.IsJordanCurve (frontier U) := hFr ▸ hC
  have hUi:U=TauCeti.filledHull (frontier U)\frontier U:=hCJ.eq_filledHull_sdiff_of_isOpen_of_isBounded hUo hUb
  have hz' : z∈TauCeti.filledHull (J '' Icc 0 1)\(J '' Icc 0 1):=by rw [hFr,←hUi];exact hz
  obtain ⟨g,hg,hgb,_⟩:=hC.exists_homeomorph_image_sphere
  have hzG:z∈g '' ball (0:ℂ) 1:=hgb.symm ▸ hz'
  obtain ⟨q,hq,rfl⟩:=hzG
  let v:ℝ→ℂ:=fun t=>g.symm (J t)
  have hvC:ContinuousOn v (Icc 0 1):=g.symm.continuous.comp_continuousOn hJ
  have hvI:InjOn v (Ico 0 1):=g.symm.injective.comp_injOn hi
  have hvN:∀t∈Icc (0:ℝ) 1,‖v t‖=1:=by
    intro t ht
    obtain ⟨w,hw,he⟩:J t∈g '' sphere 0 1:=hg ▸ mem_image_of_mem J ht
    rw [show v t=w by dsimp [v];rw [←he,g.symm_apply_apply]]
    exact mem_sphere_zero_iff_norm.1 hw
  have hqN:=mem_ball_zero_iff.1 hq
  have hv0:wind v 0≠0:=wind_circle_ne hvC hvI hvN
  have hvq:wind v q=wind v 0:=wind_const hvC (congrArg g.symm h01) (convex_ball (0:ℂ) 1).isPreconnected
    (fun p hp t ht he=>by have h:=hvN t ht;rw [he] at h;exact (mem_ball_zero_iff.1 hp).ne h) hq (mem_ball_self one_pos)
  have hvavoid:∀t∈Icc (0:ℝ) 1,v t≠q:=fun t ht he=>hqN.ne (he ▸ hvN t ht)
  have hJavoid:∀t∈Icc (0:ℝ) 1,J t≠g q:=fun t ht he=>hvavoid t ht (by dsimp [v];rw [he,g.symm_apply_apply])
  refine ⟨hJavoid,?_⟩
  intro h0
  obtain ⟨L,hLc,hLe⟩:=exists_log_path hJ hJavoid
  have hEnd:=wind_eq hLc hLe
  rw [h0,mul_zero,sub_eq_zero] at hEnd
  have hNull:FreeHtpy ({g q}:Set ℂ)ᶜ J (fun _=>g q+1):=by
    refine ⟨fun w=>g q+exp ((1-(w.re:ℂ))*L w.im),?_,fun w hw=>by simp,?_,?_,?_⟩
    · have hL':ContinuousOn (fun w:ℂ=>L w.im) (Icc 0 1 ×ℂ Icc 0 1):=hLc.comp continuous_im.continuousOn (fun w hw=>hw.2)
      exact continuousOn_const.add (((by fun_prop:Continuous fun w:ℂ=>1-(w.re:ℂ)).continuousOn.mul hL').cexp)
    · intro t ht;simp [hLe t ht]
    · intro t ht;simp
    · intro r hr;simp [hEnd]
  have hMap:MapsTo g.symm ({g q}:Set ℂ)ᶜ ({q}:Set ℂ)ᶜ:=by
    intro x hx he
    apply hx
    have e:g.symm x=q:=he
    rw [←e,g.apply_symm_apply];rfl
  have hH:=free_map hNull g.symm.continuous hMap
  have h' := CanonicalWinding.FreeHtpy.wind_eq hH (x:=q) (by simp)
  have hconst:wind (fun _ :ℝ=>g.symm (g q+1)) q=0:=by
    have hn:g.symm (g q+1)-q≠0:=sub_ne_zero.2 (fun e=>by have ee:=congrArg g e;rw [g.apply_symm_apply] at ee;simpa using ee)
    have he:=wind_eq (J:=fun _:ℝ=>g.symm (g q+1)) (q:=q) (L:=fun _=>log (g.symm (g q+1)-q)) continuousOn_const (fun _ _=>exp_log hn)
    rw [sub_self] at he
    exact (mul_eq_zero.1 he.symm).resolve_left two_pi_I_ne_zero
  exact hv0 (hvq.symm.trans (h'.trans hconst))

end GeneralMultibrot.ActualContain
