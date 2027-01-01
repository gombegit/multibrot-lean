/- Punctured phase pullback: a finite touching vertex may be omitted
from the local comparison neighborhood. Its exact marked external ray
still fixes the lift's complex root branch by continuity on the closure
of each punctured connected phase. -/
module
public import GeneralMultibrot.ActualAKLSPeriodicRaySeedPullback

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualAKLSNormalizedPolynomialLift GeneralMultibrot.ActualRelativePostcriticalIsotopy
open GeneralMultibrot.ActualAKLSNoPeriodicFatou GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.RigidityCompactness GeneralMultibrot.ActualAKLSLocalQCGlobal
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualAKLSPeriodicRaySeedPullback
namespace GeneralMultibrot.ActualAKLSPuncturedRaySeed
set_option maxHeartbeats 5000000

theorem actual_lift_near_punctured_phases {d:ℕ}(hd:2≤d)
    {a b:ℂ}{K:Set ℂ}{I:Type*}(C:I→Set ℂ)(x:I→ℂ)
    (hCover:K=⋃i,C i)(hC:∀i,IsPreconnected (C i))(hx:∀i,x i∈closure (C i))
    (hx0:∀i,x i≠0)
    {H₀ H J:ℂ→ℂ}(h₀:Continuous H₀)(hH:Injective H)(hHC:Continuous H)(hJ:Continuous J)
    (h₀0:H₀ 0=0)(hJ0:J 0=0)(hV:H a=b)
    (hK:MapsTo (criticalIter d a) K K)
    {U V:Set ℂ}(hU:IsOpen U)(hVopen:IsOpen V)(hKU:K⊆U)(hKV:K⊆V)
    (h₀C:∀z∈U,criticalIter d b (H₀ z)=H₀ (criticalIter d a z))
    (hEq:EqOn H H₀ V)
    (hLift:∀z:ℂ,criticalIter d b (J z)=H (criticalIter d a z))
    (hX:∀i,J (x i)=H₀ (x i)):
    ∃W:Set ℂ,IsOpen W∧K⊆W∧EqOn J H₀ W:=by
  let O:=U∩(criticalIter d a)⁻¹' V
  have hO:IsOpen O:=hU.inter (hVopen.preimage (by fun_prop [criticalIter]))
  have hKO:K⊆O:=fun z hz=>⟨hKU hz,hKV (hK hz)⟩
  have hCn(i:I):(C i).Nonempty:=by
    by_contra h
    have he: C i=∅:=not_nonempty_iff_eq_empty.1 h
    have hx':=hx i
    rw [he,closure_empty] at hx'
    exact hx'
  let y(i:I):ℂ:=(hCn i).choose
  have hy(i:I):y i∈C i:=(hCn i).choose_spec
  let Wᵢ (i:I):Set ℂ:=connectedComponentIn O (y i)
  have hWi(i:I):IsOpen (Wᵢ i):=hO.connectedComponentIn
  have hCsub(i:I):C i⊆Wᵢ i:=(hC i).subset_connectedComponentIn (hy i)
    (fun z hz=>hKO (hCover.symm ▸ mem_iUnion.2 ⟨i,hz⟩))
  have hWsub(i:I):Wᵢ i⊆O:=connectedComponentIn_subset O (y i)
  have hWpc(i:I):IsPreconnected (Wᵢ i):=isPreconnected_connectedComponentIn
  let W:=⋃i,Wᵢ i
  refine ⟨W,isOpen_iUnion hWi,?_,?_⟩
  · rw [hCover]
    exact iUnion_mono hCsub
  · intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    by_cases h:z=0
    · subst z;rw [hJ0,h₀0]
    have hP:IsPreconnected (Wᵢ i\({0}:Set ℂ)):=
      TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank
        (E:=ℂ) (by rw [Complex.rank_real_complex];norm_num) (hWi i) (hWpc i)
          isClosed_singleton (Set.subsingleton_singleton.isDiscrete)
    let A:=Wᵢ i\({0}:Set ℂ)
    have hxW:x i∈closure (Wᵢ i):=closure_mono (hCsub i) (hx i)
    have hxA:x i∈closure A:=
      isClosed_singleton.isOpen_compl.closure_inter (show x i∈closure (Wᵢ i)∩({0}:Set ℂ)ᶜ from
        ⟨hxW,hx0 i⟩)
    let S:=insert (x i) A
    have hScl:S⊆closure A:=insert_subset hxA subset_closure
    have hSp:IsPreconnected S:=hP.subset_closure (subset_insert _ _) hScl
    have hS0:S⊆({0}:Set ℂ)ᶜ:=insert_subset (hx0 i) (fun w hw=>hw.2)
    have hR(w:ℂ)(hw:w∈A):
        criticalIter d b (H₀ w)=H (criticalIter d a w):=by
      rw [h₀C w (hWsub i hw.1).1,hEq (hWsub i hw.1).2]
    have hRC:EqOn (fun w=>criticalIter d b (H₀ w)) (fun w=>H (criticalIter d a w)) (closure A):=
      (show EqOn _ _ A from fun w hw=>hR w hw).closure
        ((show Continuous (criticalIter d b) by fun_prop [criticalIter]).comp h₀)
        (hHC.comp (by fun_prop [criticalIter]))
    have hOff(w:ℂ)(hw:w∈S):H (criticalIter d a w)≠b:=by
      intro he
      have e:criticalIter d a w=a:=hH (he.trans hV.symm)
      have hz':w^d=0:=by simpa [criticalIter] using e
      exact hS0 hw ((pow_eq_zero_iff (by omega:d≠0)).1 hz')
    exact moving_parameter_roots_eqOn (show 0<d by omega) hSp
      (c:=fun _=>b) (g:=fun w=>H (criticalIter d a w)) hJ.continuousOn h₀.continuousOn
      (fun w _=>hLift w) (fun w hw=>hRC (hScl hw)) hOff
      (mem_insert _ _) (hX i) (mem_insert_of_mem _ (show z∈A from ⟨hi,h⟩))

theorem actual_original_boundary_rigidity_of_punctured_ray_seed {d:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈multibrotSet d)
    (haB:a∈frontier (multibrotSet d))
    {K:Set ℂ}{I:Type*}(C:I→Set ℂ)(x:I→ℂ)(u:I→ℂ)
    (hCover:K=⋃i,C i)(hC:∀i,IsPreconnected (C i))(hx:∀i,x i∈closure (C i))
    (hx0:∀i,x i≠0)
    (hKa:a∈K)(hK:MapsTo (criticalIter d a) K K)
    {Θ:Set ℂ}(hΘ:∀v∈Θ,‖v‖=1)(hPow:∀v∈Θ,v^d∈Θ)(hu:∀i,u i∈Θ)
    {H₀:ℂ→ℂ}{b₀:NoWanderingDomains.BeltramiCoeff}
    (h₀:NoWanderingDomains.IsQCAnalytic H₀ b₀)(h₀0:H₀ 0=0)(hVal:H₀ a=b)
    (hLand:∀i,Tendsto (actualRay d hd a (u i)) (𝓝[>]0) (𝓝 (x i)))
    (hLand':∀i,Tendsto (actualRay d hd b (u i)) (𝓝[>]0) (𝓝 (H₀ (x i))))
    (hMarks:RayMarks d hd a b Θ H₀)
    {U:Set ℂ}(hU:IsOpen U)(hKU:K⊆U)
    (hConj:∀z∈U,criticalIter d b (H₀ z)=H₀ (criticalIter d a z))
    {s:ℝ}(hs:0<s)(hExt:ExteriorMark d hd a b s H₀):a=b:=by
  let τ(i:ℕ):ℝ:=s/(d:ℝ)^i
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hτpos(i:ℕ):0<τ i:=div_pos hs (pow_pos hdR _)
  have hτS(i:ℕ):τ (i+1)=τ i/(d:ℝ):=by simp [τ,pow_succ,div_div]
  have hAll(i:ℕ):∃H:ℂ→ℂ,∃B:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H B∧B.K≤b₀.K∧
      RayMarks d hd a b Θ H∧ExteriorMark d hd a b (τ i) H∧
      ∃V:Set ℂ,IsOpen V∧K⊆V∧EqOn H H₀ V:=by
    induction i with
    | zero=>
      refine ⟨H₀,b₀,h₀,le_rfl,hMarks,?_,univ,isOpen_univ,subset_univ _,fun _ _=>rfl⟩
      simpa [τ] using hExt
    | succ i ih=>
      obtain ⟨H,B,hH,hB,hM,hE,V,hVo,hKV,hHV⟩:=ih
      have hHV':H a=b:=(hHV (hKV hKa)).trans hVal
      obtain ⟨J,D,hJ,hDK,hJ0,hEq,hJE⟩:=actual_normalized_polynomial_QC_lift hd ha.1 hb (hτpos i) hH hHV' hE
      have hJM:RayMarks d hd a b Θ J:=actual_ray_marks_of_normalized_lift hd ha.1 hb hΘ hPow
        hJ.1.1.continuous (div_pos (hτpos i) hdR) hJE hEq hM
      have hX(j:I):J (x j)=H₀ (x j):=actual_ray_mark_landing hd hJ.1.1.continuous (hJM _ (hu j))
        (hLand j) (hLand' j)
      obtain ⟨W,hWo,hKW,hW⟩:=actual_lift_near_punctured_phases hd C x hCover hC hx hx0
        h₀.1.1.continuous hH.1.1.injective hH.1.1.continuous hJ.1.1.continuous h₀0 hJ0 hHV' hK hU hVo hKU hKV
        hConj hHV hEq hX
      exact ⟨J,D,hJ,hDK.trans hB,hJM,(hτS i).symm ▸ hJE,W,hWo,hKW,hW⟩
  choose H B hH hBK hHM hHE hHV using hAll
  have hQC(i:ℕ):NoWanderingDomains.IsQCGeometric (H i) b₀.K:=
    NoWanderingDomains.isQCGeometric_of_isQCAnalytic b₀.one_le_K (normInf_bound_of_K_le b₀.one_le_K (hBK i)) (hH i)
  have hd1:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hτlim:Tendsto τ atTop (𝓝 0):=by
    have hP:=tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hdR.le) ((inv_lt_one₀ hdR).2 hd1)
    have hM:=hP.const_mul s
    rw [mul_zero] at hM
    refine hM.congr ?_
    intro i
    dsimp [τ]
    rw [inv_pow,div_eq_mul_inv]
  obtain ⟨hBi,hBh,hBn,hBc⟩:=actual_exterior_conjugacy d hd ha.1 hb
  exact boundary_rigidity_from_finite_comparisons d hd haB
    (actual_repellingInfinite_boundary_no_interior hd ha haB) hQC hBi hBh hBn hBc
    (fun i z hz=>exterior_mark_actual_eq hd ha.1 hb (hτpos i).le (hHE i) hz) hτlim


end GeneralMultibrot.ActualAKLSPuncturedRaySeed
