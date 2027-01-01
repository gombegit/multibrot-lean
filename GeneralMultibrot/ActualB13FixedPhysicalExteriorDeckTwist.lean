/- FIXED physical Böttcher exterior integer calibration. Both the high
threshold and lower support radius are chosen before the integer.
The fixed target control compact is fixed for every horizon.
The ordinary integer twist is conjugated by a genuine global
QC extension of the true high exterior Böttcher chart. The
entire filled Julia set and arbitrary prescribed compact
finite path data are fixed, and the true high exterior is
fixed pointwise. The literal lifted lower real mark is
shifted by the chosen integer. -/
module
public import GeneralMultibrot.ActualAKLSLogCollarCalibration
public import GeneralMultibrot.ActualB13NormalizedComparisonQC
public import GeneralMultibrot.ActualCanonicalExteriorPair
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualCanonicalExteriorPair
open GeneralMultibrot.ActualAKLSLogCollarCalibration GeneralMultibrot.ActualAKLSHomotheticLogLift GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2600000

theorem actual_fixed_physical_exterior_deck_twist {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    (X:ℂ≃ₜℂ){βX:NoWanderingDomains.BeltramiCoeff}(hX:NoWanderingDomains.IsQCAnalytic X βX)
    {Rχ:ℝ}(hχ:∀w:ℂ,Rχ≤‖w‖→X w=globalChi d hd c w)
    {Extra:Set ℂ}(hExtra:IsCompact Extra):
    ∃r R:ℝ,1<r∧r<R∧∀k:ℤ,
      ∃T:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic T β∧
      EqOn T id (filledJuliaSet d c∪Extra)∧
      ∃M:ℂ→ℂ,Continuous M∧(∀z,(M z).re=z.re)∧
        (∀z:ℂ,0<z.re→T (globalChi d hd c (exp z))=globalChi d hd c (exp (M z)))∧
        (∀z,‖exp z‖≤r→M z=z-(k:ℂ)*angularDeck)∧
        (∀z,R≤‖exp z‖→M z=z):=by
  let E:=actual_global_exterior_pair hd hc
  obtain ⟨S,hS⟩:=(hExtra.image X.symm.continuous).isBounded.subset_closedBall (0:ℂ)
  let r:=max 2 (max Rχ S)
  let R:=r+1
  have hr:1<r:=one_lt_two.trans_le (le_max_left _ _)
  have hrR:r<R:=by dsimp[R];linarith
  have hRχ:Rχ≤r:=(le_max_left _ _).trans (le_max_right _ _)
  have hSr:S≤r:=(le_max_right _ _).trans (le_max_right _ _)
  refine ⟨r,R,hr,hrR,?_⟩
  intro k
  obtain ⟨U,βU,hU,hU0,N,hNc,hNE,hNr,hNlow,hNhigh⟩:=
    actual_standard_log_twist (zero_lt_one.trans hr) hrR k
  let Uhome:=hU.1.1.homeomorph U
  have hUhome:NoWanderingDomains.IsQCAnalytic Uhome βU:=hU
  let T:=X.symm.trans (Uhome.trans X)
  obtain ⟨βT,hT⟩:=actual_normalized_comparison_QC X X Uhome hX hX hUhome
  have hT':NoWanderingDomains.IsQCAnalytic T βT:=hT
  have hNorm(w:ℂ):‖U w‖=‖w‖:=by
    by_cases e:w=0
    · simp[e,hU0]
    · obtain ⟨z,hz⟩:∃z:ℂ,exp z=w:=⟨log w,exp_log e⟩
      rw[←hz,←hNE,norm_exp,norm_exp,hNr]
  have hUId(w:ℂ)(hw:‖w‖≤r):U w=w:=by
    by_cases e:w=0
    · simpa[e] using hU0
    · have he:exp (log w)=w:=exp_log e
      have h:=hNlow (log w) (by rwa[he])
      rw[←he,←hNE,h]
  have hInside(z:ℂ)(hz:z∈filledJuliaSet d c):‖X.symm z‖≤r:=by
    by_contra! h
    have hw:X.symm z∈exterior:=by exact hr.trans h
    have he:=hχ (X.symm z) (hRχ.trans h.le)
    rw[X.apply_symm_apply] at he
    exact E.phi_maps hw (he ▸ hz)
  have hLowPhys(z:ℂ)(hz:0<z.re)(hLow:‖exp z‖≤r):‖X.symm (globalChi d hd c (exp z))‖≤r:=by
    by_contra! h
    have hW:X.symm (globalChi d hd c (exp z))∈exterior:=hr.trans h
    have hZ:exp z∈exterior:=by change 1<‖exp z‖;rw[norm_exp,Real.one_lt_exp_iff];exact hz
    have he:=hχ (X.symm (globalChi d hd c (exp z))) (hRχ.trans h.le)
    rw[X.apply_symm_apply] at he
    have hEq:exp z=X.symm (globalChi d hd c (exp z)):=by
      have H:=congrArg (globalPhi d hd c) he
      rwa[E.left _ hZ,E.left _ hW] at H
    rw[←hEq] at h
    exact (not_le_of_gt h) hLow
  have hFix(z:ℂ)(hz:‖X.symm z‖≤r):T z=z:=by
    change X (U (X.symm z))=z
    rw[hUId _ hz,X.apply_symm_apply]
  let M:=fun z:ℂ=>N z-(k:ℂ)*angularDeck
  have hM:Continuous M:=hNc.sub continuous_const
  have hDeck:exp ((k:ℂ)*angularDeck)=1:=exp_int_deck k
  have hDeckRe:((k:ℂ)*angularDeck).re=0:=by
    unfold angularDeck
    simp[mul_re,mul_im]
  have hMr(z:ℂ):(M z).re=z.re:=by simp[M,sub_re,hNr,hDeckRe]
  have hMe(z:ℂ):exp (M z)=U (exp z):=by dsimp[M];rw[exp_sub,hDeck,div_one,hNE]
  refine ⟨T,βT,hT',?_,M,hM,hMr,?_,?_,?_⟩
  · intro z hz
    change T z=z
    rcases hz with hz|hz
    · exact hFix z (hInside z hz)
    · have H:X.symm z∈closedBall (0:ℂ) S:=hS (mem_image_of_mem _ hz)
      exact hFix z ((mem_closedBall_zero_iff.1 H).trans hSr)
  · intro z hz
    by_cases hLow:‖exp z‖≤r
    · rw[hFix _ (hLowPhys z hz hLow),hMe,hUId _ hLow]
    · have h: r<‖exp z‖:=not_le.1 hLow
      have h1:X (exp z)=globalChi d hd c (exp z):=hχ _ (hRχ.trans h.le)
      have h2:X (U (exp z))=globalChi d hd c (U (exp z)):=hχ _ (by rw[hNorm];exact hRχ.trans h.le)
      change X (U (X.symm (globalChi d hd c (exp z))))=_
      rw[←h1,X.symm_apply_apply,h2,hMe]
  · intro z hz
    change N z-(k:ℂ)*angularDeck=z-(k:ℂ)*angularDeck
    rw[hNlow _ hz]
  · intro z hz
    change N z-(k:ℂ)*angularDeck=z
    rw[hNhigh _ hz,add_sub_cancel_right]

end GeneralMultibrot.ActualNormalizedFilledEnd
