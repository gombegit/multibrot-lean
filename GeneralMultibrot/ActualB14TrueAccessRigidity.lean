/- Actual degree-general B14 RIGIDITY CONSUMER. The geometry
produces one uniform QC comparison at every finite true
E-prefix, after the separate Eaux upgrade. Lift the polynomial
N times through that literal true E family, losing one mark
per lift but lowering the exterior cutoff by d while keeping
the SAME distortion bound. Existing shrinking-cutoff rigidity
then identifies the actual boundary parameters. This theorem
does not assume MLC, hyperbolicity density, or the desired
rigidity conclusion. Uniform metric gluing, as a distinct
geometric producer, is still exposed at the final wrapper. -/
module
public import GeneralMultibrot.ActualB14UniformMetricTrueAccessCmp
public import GeneralMultibrot.ActualB14TrueEPolynomialPullbackStep
public import GeneralMultibrot.ActualAKLSMarkedCyclePullbackRigidity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualAKLSNormalizedPolynomialLift GeneralMultibrot.ActualRelativePostcriticalIsotopy
open GeneralMultibrot.ActualAKLSNoPeriodicFatou GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.RigidityCompactness GeneralMultibrot.ActualAKLSLocalQCGlobal
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 6000000

theorem actual_outer_strip_gives_exteriorMark
    {d:ℕ}(hd:2≤d){a b:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {δ:ℝ}(hδ:0<δ){H:ℂ→ℂ}
    (hOuter:∀t≥δ,∀A:ℝ,H (directPhysicalStrip hd a (t,A))=directPhysicalStrip hd b (t,A)):
    ExteriorMark d hd a b δ H:=by
  intro z hz
  let t:=greenPotential d a z
  let C:=globalChart d hd
  have ht:0<t:=hδ.trans hz
  have hDom:(a,z)∈dynamicalDomain d:=by
    change greenPotential d a 0<greenPotential d a z
    rw[greenPotential_zero_of_mem hd ha]
    exact ht
  let w:=globalPhi d hd a z
  have hw:‖w‖=Real.exp t:=C.phi_norm _ hDom
  let u:=w/(Real.exp t:ℂ)
  have hExp:(Real.exp t:ℂ)≠0:=by exact_mod_cast (Real.exp_pos t).ne'
  have hu:‖u‖=1:=by
    dsimp[u]
    rw[norm_div,hw,norm_real,Real.norm_of_nonneg (Real.exp_pos t).le,div_self (Real.exp_pos t).ne']
  obtain ⟨A,hA⟩:=ActualCoLandingPeriod.exists_real_angle hu
  have hArg:(Real.exp t:ℂ)*phaseAngle A=w:=by
    rw[hA]
    dsimp[u]
    field_simp [hExp]
  have hZ:directPhysicalStrip hd a (t,A)=z:=by
    change globalChi d hd a ((Real.exp t:ℂ)*phaseAngle A)=z
    rw[hArg]
    exact C.chi_phi _ hDom
  rw[←hZ,hOuter t hz.le A]
  refine ⟨?_,?_⟩
  · rw[directPhysicalStrip_green hd hb ht]
    exact ht
  · change globalPhi d hd b (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle A) t)=
      globalPhi d hd a (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle A) t)
    rw[ray_phi hd C hb (norm_phaseAngle _) ht,ray_phi hd C ha (norm_phaseAngle _) ht]

theorem actual_prefix_finite_postcritical_mono {d:ℕ}{c:ℂ}{m M:ℕ}(h:m≤M):
    finitePostcritical d c m⊆finitePostcritical d c M:=by
  rintro z ⟨k,hk,rfl⟩
  exact ⟨k,⟨hk.1,hk.2.trans h⟩,rfl⟩

theorem actual_true_access_uniform_rigidity
    {d:ℕ}{hd:2≤d}{a b:ℂ}{p:ℕ→ℕ}{l:ℕ}{r Λ R C δ:ℝ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(haB:a∈frontier (multibrotSet d))
    (hp:0<p 0)(hMono:StrictMono p)(hl:1≤l)(hδ:0<δ)
    (S:ActualGeneralSide hd a p l r Λ R C δ)(T:ActualGeneralSide hd b p l r Λ R C δ)
    (hUniform:ActualUniformTrueAccessComparison S T):a=b:=by
  obtain ⟨K,hK,hAll⟩:=hUniform
  have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hdRp:0<(d:ℝ):=zero_lt_one.trans hdR
  let τ:ℕ→ℝ:=fun i=>δ/(d:ℝ)^i
  have hτpos(i:ℕ):0<τ i:=div_pos hδ (pow_pos hdRp _)
  have hτle(i:ℕ):τ i≤δ:=div_le_self hδ.le (one_le_pow₀ hdR.le)
  have hτsucc(i:ℕ):τ (i+1)=τ i/(d:ℝ):=by simp[τ,pow_succ,div_div]
  have hpGrowth:∀n:ℕ,n+1≤p n:=by
    intro n
    induction n with
    | zero=>omega
    | succ n ih=>exact Nat.succ_le_of_lt (ih.trans_lt (hMono (Nat.lt_succ_self n)))
  have hFinite(N:ℕ):∃H:ℂ→ℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H β∧β.K≤K∧ExteriorMark d hd a b (τ N) H:=by
    let M:=p (l*N+1)
    have hNM:N+2≤M:=by
      have hn:N≤l*N:=Nat.le_mul_of_pos_left N (by omega)
      have h:=hpGrowth (l*N+1)
      dsimp[M]
      omega
    obtain ⟨J,β,hJ,hJK,hJo,hJext,hJm,hJE⟩:=hAll N
    have hInd(i:ℕ)(hi:i≤N):∃H:ℂ→ℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H β∧β.K≤K∧ExteriorMark d hd a b (τ i) H∧
      (∀k<M-i,H (actualSideMark d a k)=actualSideMark d b k)∧
      ∀k<M-i,Lnd (finitePostcritical d b (M-i))ᶜ (H∘S.E N k) (T.E N k):=by
      induction i with
      | zero=>
        exact ⟨J,β,hJ,hJK,by simpa[τ] using actual_outer_strip_gives_exteriorMark hd ha.1 hb.1 hδ hJext,
          by simpa[M] using hJm,by simpa[M] using hJE⟩
      | succ i ih=>
        obtain ⟨H,β,hH,hHK,hExt,hMk,hCl⟩:=ih (by omega)
        have hM:2≤M-i:=by omega
        have hA(k:ℕ)(hk:k<M-i):LandedPath (finitePostcritical d a (M-i))ᶜ (actualSideStart hd a δ k)
            (actualSideMark d a k) (S.E N k):=by
          have h:=S.E_pth N k (show k<p (l*N+1) by change k<M;omega)
          exact ⟨h.1,h.2.1.mono_right (compl_subset_compl.2 (actual_prefix_finite_postcritical_mono (Nat.sub_le M i))),h.2.2⟩
        have hB(k:ℕ)(hk:k<M-i):LandedPath (finitePostcritical d b (M-i))ᶜ (actualSideStart hd b δ k)
            (actualSideMark d b k) (T.E N k):=by
          have h:=T.E_pth N k (show k<p (l*N+1) by change k<M;omega)
          exact ⟨h.1,h.2.1.mono_right (compl_subset_compl.2 (actual_prefix_finite_postcritical_mono (Nat.sub_le M i))),h.2.2⟩
        obtain ⟨J',β',hJ',hJK',hExt',hMk',hCl'⟩:=actual_true_E_polynomial_pullback_step hd hM ha hb
          hδ (hτpos i) (hτle i) (S.E N) (T.E N) hA hB
          (fun k hk=>S.E_step N k (by change k+1<M;omega))
          (fun k hk=>T.E_step N k (by change k+1<M;omega))
          hH hExt hMk hCl
        have he:M-i-1=M-(i+1):=by omega
        exact ⟨J',β',hJ',hJK'.trans hHK,(hτsucc i).symm ▸ hExt',by simpa only[he] using hMk',
          by simpa only[he] using hCl'⟩
    obtain ⟨H,β,hH,hHK,hE,_,_⟩:=hInd N le_rfl
    exact ⟨H,β,hH,hHK,hE⟩
  choose H β hH hHK hExt using hFinite
  have hQC(i:ℕ):NoWanderingDomains.IsQCGeometric (H i) K:=
    NoWanderingDomains.isQCGeometric_of_isQCAnalytic hK (normInf_bound_of_K_le hK (hHK i)) (hH i)
  have hτlim:Tendsto τ atTop (𝓝 0):=by
    have hP:=tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hdRp.le) ((inv_lt_one₀ hdRp).2 hdR)
    have hT:=hP.const_mul δ
    rw[mul_zero] at hT
    refine hT.congr ?_
    intro i
    dsimp[τ]
    rw[inv_pow,div_eq_mul_inv]
  obtain ⟨hBi,hBh,hBn,hBc⟩:=actual_exterior_conjugacy d hd ha.1 hb.1
  exact boundary_rigidity_from_finite_comparisons d hd haB
    (actual_repellingInfinite_boundary_no_interior hd ha haB) hQC hBi hBh hBn hBc
    (fun i z hz=>exterior_mark_actual_eq hd ha.1 hb.1 (hτpos i).le (hExt i) hz) hτlim

theorem actual_general_B14_rigidity_from_uniform_metric_gluing
    {d:ℕ}{hd:2≤d}{a b:ℂ}{p:ℕ→ℕ}{l bnd:ℕ}{r Λ R C δ:ℝ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(haB:a∈frontier (multibrotSet d))
    (Q:ActualSideCombinatorics p l bnd δ)
    (S:ActualGeneralSide hd a p l r Λ R C δ)(T:ActualGeneralSide hd b p l r Λ R C δ)
    (hCmp:ActualGeneralCmp S T)(hUniform:ActualUniformMetricReferenceComparison S T):a=b:=
  actual_true_access_uniform_rigidity ha hb haB Q.root Q.mono Q.stride Q.δpos S T
    (actual_uniform_metric_reference_upgrade ha hb Q.δpos S T hCmp hUniform)

end GeneralMultibrot.ActualNormalizedFilledEnd
