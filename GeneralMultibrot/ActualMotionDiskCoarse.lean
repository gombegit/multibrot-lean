/- True coordinate changes of half-time motions obey uniform coarse
hyperbolic estimates in both directions, including near the boundary. -/
module
public import GeneralMultibrot.ActualMotionDiskPD
@[expose] public section
noncomputable section
open Set Function Filter Topology Metric Complex
open scoped Real ComplexConjugate
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.Slod
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1800000

def diskRecentering (M:Motion) (s:ℂ)(hs:‖s‖<1):Motion where
  H:=fun t=>(M.H s).symm.trans (M.H (mob s t))
  start:=fun z=>by simp [mob_zero]
  hol:=fun z=>(M.hol ((M.H s).symm z)).comp (differentiableOn_mob hs) (mapsTo_mob hs)
  cont:=by
    have hD:ContinuousOn (fun p:ℂ × ℂ=>(mob s p.1,(M.H s).symm p.2)) (ball 0 1 ×ˢ univ):=
      ((differentiableOn_mob hs).continuousOn.comp (continuous_fst.continuousOn (s:=ball (0:ℂ) 1 ×ˢ (univ:Set ℂ))) (fun p hp=>hp.1)).prodMk
        ((M.H s).symm.continuous.comp continuous_snd).continuousOn
    exact M.cont.comp hD (fun p hp=>⟨mapsTo_mob hs hp.1,mem_univ _⟩)
  cont_symm:=by
    have hD:ContinuousOn (fun p:ℂ × ℂ=>(mob s p.1,p.2)) (ball 0 1 ×ˢ univ):=
      ((differentiableOn_mob hs).continuousOn.comp (continuous_fst.continuousOn (s:=ball (0:ℂ) 1 ×ˢ (univ:Set ℂ))) (fun p hp=>hp.1)).prodMk
        continuous_snd.continuousOn
    exact (M.H s).continuous.comp_continuousOn (M.cont_symm.comp hD (fun p hp=>⟨mapsTo_mob hs hp.1,mem_univ _⟩))

lemma diskRecentering_back (M:Motion) (s:ℂ)(hs:‖s‖<1):
    (diskRecentering M s hs).H (-s)=(M.H s).symm:=by
  have h:mob s (-s)=0:=by simp [mob]
  ext z
  change M.H (mob s (-s)) ((M.H s).symm z)=(M.H s).symm z
  rw [h,M.start]

lemma pd_relative_upper {x y:ℂ}(hx:‖x‖<1)(hy:‖y‖<1):
    pd x y≤‖x-y‖/(1-‖x‖):=by
  have hDen:1-‖x‖≤‖1-conj x*y‖:=by
    have h:=norm_sub_norm_le (1:ℂ) (conj x*y)
    rw [norm_one,norm_mul,RCLike.norm_conj] at h
    nlinarith [mul_nonneg (norm_nonneg x) (show 0≤1-‖y‖ by linarith)]
  rw [←pd_eq_φ,Pick.φ,norm_div,norm_sub_rev]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) hDen

lemma dd_zero_formula (x:ℂ):dd 0 x=Real.log ((1+‖x‖)/(1-‖x‖)):=by rw [dd,pd_zero]
lemma dd_zero_half:dd 0 (1/2:ℂ)=Real.log 3:=by rw [dd_zero_formula];norm_num

lemma disk_small_chain_up (δ:ℝ)(hδ:0<δ)(hδ1:δ≤1/2){g:ℂ→ℂ}
    (hg:∀x:ℂ,‖x‖<1→‖g x‖<1)
    (hsmall:∀x y:ℂ,‖x‖<1→‖y‖<1→pd x y≤δ→pd (g x) (g y)≤1/2):
    ∀ x y:ℂ,‖x‖<1→‖y‖<1→
      dd (g x) (g y)≤(Real.log 3*(1+1/(-Real.log (1-δ))))*(1+dd x y):=by
  intro x y hx hy
  let q:=1-δ
  have hq:0<q:=by dsimp [q];linarith
  have hq1:q<1:=by dsimp [q];linarith
  have hqn:0< -Real.log q:=neg_pos.mpr (Real.log_neg hq hq1)
  let v:=mob (-x) y
  let r:=‖v‖
  have hr:0≤r:=norm_nonneg _
  have hr1:r<1:=mob_neg_lt hx hy
  have hdd:dd x y=Real.log ((1+r)/(1-r)):=by rw [dd_mob,dd_zero_formula]
  by_cases hr0:r=0
  · have hv:v=0:=norm_eq_zero.1 hr0
    have he:x=y:=by
      have h:=mob_neg_mob hx hy
      change mob x v=y at h
      rwa [hv,mob_zero] at h
    rw [he,dd_self,dd_self]
    have hlog:0≤Real.log 3:=Real.log_nonneg (by norm_num)
    have hq' : 0< -Real.log (1-δ):=hqn
    positivity
  have hrp:0<r:=lt_of_le_of_ne hr (Ne.symm hr0)
  let η:=v/(r:ℂ)
  have hη:‖η‖=1:=by rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hr,div_self hr0]
  have hv:r*η=v:=by
    dsimp [η];rw [mul_div_cancel₀ _ (by exact_mod_cast hr0)]
  let L:=(-Real.log (1-r))/(-Real.log q)
  have hL:0≤L:=div_nonneg (neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))) hqn.le
  let m:=⌈L⌉₊
  have hm:(m:ℝ)≤L+1:=(Nat.ceil_lt_add_one hL).le
  have hmL:L≤m:=Nat.le_ceil _
  have hpow:q^m≤1-r:=by
    apply (Real.log_le_log_iff (by positivity) (by linarith)).1
    rw [Real.log_pow]
    have hh: -Real.log (1-r) ≤ (m:ℝ)*(-Real.log q):=(div_le_iff₀ hqn).1 hmL
    linarith
  let a:ℕ→ℝ:=fun i=>min r (1-q^i)
  have haq (i:ℕ):0≤a i∧a i≤r:=by
    refine ⟨le_min hr (sub_nonneg.mpr (pow_le_one₀ hq.le hq1.le)),min_le_left _ _⟩
  have ha0:a 0=0:=by simp [a,min_eq_right hr]
  have ham:a m=r:=by dsimp [a];exact min_eq_left (by linarith)
  have had (i:ℕ):0≤a (i+1)-a i∧a (i+1)-a i≤δ*(1-a i):=by
    have hP:0<q^i:=pow_pos hq _
    have hNext:1-q^i≤1-q^(i+1):=by rw [pow_succ];nlinarith
    constructor
    · exact sub_nonneg.2 (min_le_min_left _ hNext)
    · dsimp [a]
      by_cases hi:r≤1-q^i
      · rw [min_eq_left hi,min_eq_left (hi.trans hNext),sub_self]
        exact mul_nonneg hδ.le (by linarith)
      · have hi':1-q^i≤r:=le_of_not_ge hi
        rw [min_eq_right hi']
        have hbound:=min_le_right r (1-q^(i+1))
        rw [pow_succ] at hbound ⊢
        dsimp [q] at hbound ⊢
        nlinarith
  let z:ℕ→ℂ:=fun i=>mob x ((a i:ℂ)*η)
  have hN (i:ℕ):‖(a i:ℂ)*η‖=a i:=by rw [norm_mul,hη,mul_one,Complex.norm_real,Real.norm_of_nonneg (haq i).1]
  have hz (i:ℕ):‖z i‖<1:=norm_mob_lt hx (by rw [hN];exact (haq i).2.trans_lt hr1)
  have hz0:z 0=x:=by simp [z,ha0,mob_zero]
  have hzm:z m=y:=by dsimp [z];rw [ham,hv];exact mob_neg_mob hx hy
  have hzpd (i:ℕ):pd (z i) (z (i+1))≤δ:=by
    have hA:‖(a i:ℂ)*η‖<1:=by rw [hN];exact (haq i).2.trans_lt hr1
    have hB:‖(a (i+1):ℂ)*η‖<1:=by rw [hN];exact (haq (i+1)).2.trans_lt hr1
    have hddEq:dd (z i) (z (i+1))=dd ((a i:ℂ)*η) ((a (i+1):ℂ)*η):=dd_mob_mob hx hA hB
    refine (pd_le_of_dd (hz i) (hz (i+1)) hA hB hddEq.le).trans ?_
    apply (pd_relative_upper hA hB).trans
    rw [hN,←sub_mul,norm_mul,hη,mul_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg (had i).1]
    exact (div_le_iff₀ (by linarith [(haq i).2])).2 (had i).2
  have hStep (i:ℕ):dd (g (z i)) (g (z (i+1)))≤Real.log 3:=by
    rw [←dd_zero_half]
    apply dd_le_dd (by simp) (by norm_num)
    rw [pd_zero]
    norm_num
    exact hsmall _ _ (hz i) (hz (i+1)) (hzpd i)
  have hSum (i:ℕ):dd (g x) (g (z i))≤(i:ℝ)*Real.log 3:=by
    induction i with
    | zero=>rw [hz0,dd_self];simp
    | succ i ih=>
      have h:=dd_tri (hg x hx) (hg _ (hz i)) (hg _ (hz (i+1)))
      have h2:=h.trans (add_le_add ih (hStep i))
      push_cast
      linarith
  have h0:=hSum m
  rw [hzm] at h0
  have hLog:0≤Real.log 3:=Real.log_nonneg (by norm_num)
  have hLdd:L≤dd x y/(-Real.log q):=by
    dsimp [L]
    rw [hdd]
    apply div_le_div_of_nonneg_right _ hqn.le
    rw [Real.log_div (by positivity) (by linarith : 1-r≠0)]
    have h:=Real.log_nonneg (show 1≤1+r by linarith)
    linarith
  apply h0.trans
  have hM: (m:ℝ)≤dd x y/(-Real.log q)+1:=hm.trans (by linarith [hLdd])
  have hD0:=dd_nonneg hx hy
  have hBound: (m:ℝ)≤(1+1/(-Real.log q))*(1+dd x y):=by
    refine hM.trans ?_
    rw [div_eq_mul_inv,one_div]
    nlinarith [inv_nonneg.mpr hqn.le,hD0]
  calc (m:ℝ)*Real.log 3≤((1+1/(-Real.log q))*(1+dd x y))*Real.log 3 :=
        mul_le_mul_of_nonneg_right hBound hLog
    _=(Real.log 3*(1+1/(-Real.log (1-δ))))*(1+dd x y):=by dsimp [q];ring
theorem actual_motion_disk_coarse_both :
    ∃ C:ℝ,1≤C∧∀ (M:Motion) (s:ℂ),‖s‖≤1/2→
      ∀ {U V:Set ℂ} {z w:ℂ},IsOpen U→Uᶜ.Nonempty→IsOpen V→
      ∀ (B:BasinDisc U z) (D:BasinDisc V w),M.H s '' U=V→
      ∀ x y:ℂ,‖x‖<1→‖y‖<1→
        let g:=fun a=>D.φ (M.H s (B.ψ a))
        dd (g x) (g y)≤C*(1+dd x y)∧dd x y≤C*(1+dd (g x) (g y)):=by
  obtain ⟨δ,hδ,hδ1,hPd⟩:=actual_motion_disk_pd_small (1/2) (by norm_num) (by norm_num)
  let C₀ := Real.log 3*(1+1/(-Real.log (1-δ)))
  let C:=max 1 C₀
  refine ⟨C,le_max_left _ _,?_⟩
  intro M s hs U V z w hU hUn hV B D hMV x y hx hy
  let g:=fun a:ℂ=>D.φ (M.H s (B.ψ a))
  have hg (a:ℂ)(ha:‖a‖<1):‖g a‖<1:=
    mem_ball_zero_iff.1 (D.normφ.mapsTo (hMV ▸ mem_image_of_mem _ (B.ψbij.mapsTo (mem_ball_zero_iff.2 ha))))
  have hu:=disk_small_chain_up δ hδ hδ1 hg (hPd M s hs hU hUn hV B D hMV) x y hx hy
  have hS:‖s‖<1:=hs.trans_lt (by norm_num)
  let N:=diskRecentering M s hS
  have hNS:N.H (-s)=(M.H s).symm:=diskRecentering_back M s hS
  have hNV:N.H (-s) '' V=U:=by rw [hNS,←hMV,←image_comp];simp
  have hVn:Vᶜ.Nonempty:=by rw [←hMV,←Set.image_compl_eq (M.H s).bijective];exact hUn.image _
  have hneg:‖-s‖≤1/2:=by simpa using hs
  let k:=fun a:ℂ=>B.φ (N.H (-s) (D.ψ a))
  have hk (a:ℂ)(ha:‖a‖<1):‖k a‖<1:=
    mem_ball_zero_iff.1 (B.normφ.mapsTo (hNV ▸ mem_image_of_mem _ (D.ψbij.mapsTo (mem_ball_zero_iff.2 ha))))
  have hkg (a:ℂ)(ha:‖a‖<1):k (g a)=a:=by
    dsimp [g,k]
    rw [D.inv.2 (hMV ▸ mem_image_of_mem _ (B.ψbij.mapsTo (mem_ball_zero_iff.2 ha))),hNS,Homeomorph.symm_apply_apply]
    exact B.inv.1 (mem_ball_zero_iff.2 ha)
  have hl:=disk_small_chain_up δ hδ hδ1 hk (hPd N (-s) hneg hV hVn hU D B hNV) (g x) (g y)
    (hg x hx) (hg y hy)
  rw [hkg x hx,hkg y hy] at hl
  change dd (g x) (g y)≤C*(1+dd x y) ∧ dd x y≤C*(1+dd (g x) (g y))
  exact ⟨hu.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C₀) (by linarith [dd_nonneg hx hy])),
    hl.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C₀) (by linarith [dd_nonneg (hg x hx) (hg y hy)]))⟩
end GeneralMultibrot.ActualMotionQuasisymmetry
