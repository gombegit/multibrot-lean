/-  One fixed actual reference piece is selected from the same
normal-limit cohort. Every nearby member is related to it by an
actual ambient correction and its inverse, with common constants.
The reference piece is not a fictitious limiting domain. -/
module
public import GeneralMultibrot.ActualB14PieceQcAtlasAmbientFamily
public import GeneralMultibrot.ActualB14PieceQcRoundRelativeMap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.ActualUniformGRTubingQC
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 4000000

def collarBand (ρ:ℝ):Set ℂ:={w|1/ρ≤‖w‖∧‖w‖≤ρ}

lemma actual_pieAnn_preconnected {r:ℝ}(hr:1<r):IsPreconnected (pieAnn r):=by
  let S:Set (ℝ × ℂ):=Ioo (1/r) r×ˢ sphere 0 1
  let g:ℝ × ℂ→ℂ:=fun p=>(p.1:ℂ)*p.2
  have hS:IsPreconnected S:=isPreconnected_Ioo.prod (isPreconnected_sphere (by rw[Complex.rank_real_complex];norm_num) 0 1)
  have hg:Continuous g:=(Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd
  have hp:0<1/r:=one_div_pos.2 (zero_lt_one.trans hr)
  have he:g '' S=pieAnn r:=by
    ext z
    constructor
    · rintro ⟨⟨a,u⟩,ha,rfl⟩
      have hu:‖u‖=1:=mem_sphere_zero_iff_norm.1 ha.2
      change 1/r<‖(a:ℂ)*u‖∧‖(a:ℂ)*u‖<r
      rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (hp.trans ha.1.1).le,hu,mul_one]
      exact ha.1
    · intro hz
      have hpos:0<‖z‖:=hp.trans hz.1
      refine ⟨(‖z‖,z/(‖z‖:ℂ)),⟨hz,?_⟩,?_⟩
      · apply mem_sphere_zero_iff_norm.2
        rw[norm_div,Complex.norm_real,Real.norm_of_nonneg hpos.le,div_self hpos.ne']
      · dsimp[g];field_simp
  rw[←he]
  exact hS.image _ hg.continuousOn

lemma actual_pieAnn_open (r:ℝ):IsOpen (pieAnn r):=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma actual_collarBand_compact (ρ:ℝ):IsCompact (collarBand ρ):=by
  have hClosed:IsClosed (collarBand ρ):=(isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  exact (isCompact_closedBall (0:ℂ) ρ).of_isClosed_subset hClosed (fun z hz=>mem_closedBall_zero_iff.2 hz.2)

lemma actual_collarBand_subset_ann {ρ s:ℝ}(hρ:1<ρ)(hs:ρ<s):collarBand ρ⊆pieAnn s:=by
  have hi:1/s<1/ρ:=one_div_lt_one_div_of_lt (zero_lt_one.trans hρ) hs
  exact fun z hz=>⟨hi.trans_le hz.1,hz.2.trans_lt hs⟩

/-- Alignment of paired ambient corrections on the central band
is exactly the actual RoundPatch interface, including inversion
of the physical outer collar coordinate. -/
theorem actual_collarBand_alignment {ι:Type*}[Fintype ι]{r ρ:ℝ}(hρ:1<ρ)
    (P Q:RoundAtlas ι r)(H:ℂ≃ₜℂ)
    (h:∀i w,w∈collarBand ρ→H (pieCollar P.A P.B i w)=pieCollar Q.A Q.B i w):
    RoundBandAlignment P Q H ρ:=by
  constructor
  · intro z hz hz'
    have hp:0<‖P.A z‖:=(one_div_pos.2 (zero_lt_one.trans hρ)).trans_le hz
    have hw:(P.A z)⁻¹∈collarBand ρ:=by
      change 1/ρ≤‖(P.A z)⁻¹‖∧‖(P.A z)⁻¹‖≤ρ
      rw[norm_inv]
      exact ⟨by rw[one_div];exact (inv_le_inv₀ (zero_lt_one.trans hρ) hp).2 hz',by
        have hh:‖P.A z‖⁻¹≤(1/ρ)⁻¹:=(inv_le_inv₀ hp (one_div_pos.2 (zero_lt_one.trans hρ))).2 hz
        simpa only[one_div,inv_inv] using hh⟩
    have he:=h none (P.A z)⁻¹ hw
    change H (P.A.symm ((P.A z)⁻¹)⁻¹)=Q.A.symm ((P.A z)⁻¹)⁻¹ at he
    simpa [patchOuter] using he
  · intro i z hz hz'
    have he:=h (some i) (P.B i z) ⟨hz,hz'⟩
    change H ((P.B i).symm (P.B i z))=(Q.B i).symm (P.B i z) at he
    simpa [patchInner] using he

/-- Existence of the actual fixed reference atlas and a common
bilipschitz ambient comparison family. No uniform bound on the
original per-parameter comparison F is used. -/
theorem actual_one_fixed_reference_ambient {ι:Type*}[Fintype ι]{r ρ:ℝ}(hρ:1<ρ)(hρr:ρ<r)
    (P:ℕ→RoundAtlas ι r)(R s:ℝ)(hs:0<s)
    (hBound:∀n i,∀w∈pieAnn r,‖pieCollar (P n).A (P n).B i w‖≤R)
    (hBig:∀n i,s≤diam (pieCollar (P n).A (P n).B i '' sphere (0:ℂ) 1))
    (hHol:∀n i,DifferentiableOn ℂ (pieCollar (P n).A (P n).B i) (pieAnn r))
    (hInj:∀n i,InjOn (pieCollar (P n).A (P n).B i) (pieAnn r))
    (hDis:∀n i j,i≠j→Disjoint (pieCollar (P n).A (P n).B i '' pieAnn r)
      (pieCollar (P n).A (P n).B j '' pieAnn r))
    (𝒰:Ultrafilter ℕ):∃m:ℕ,∃K:ℝ,∃g:Option ι→ℂ→ℂ,2≤K∧
    (∀i,TendstoLocallyUniformlyOn (fun n=>pieCollar (P n).A (P n).B i) (g i) (𝒰:Filter ℕ) (pieAnn r))∧
    (∀i,DifferentiableOn ℂ (g i) (pieAnn r))∧(∀i,InjOn (g i) (pieAnn r))∧
    ∀ᶠ n in (𝒰:Filter ℕ),∃H:ℂ≃ₜℂ,∃β γ:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H β∧NoWanderingDomains.IsQCAnalytic H.symm γ∧
      β.K≤K∧γ.K≤K∧RoundBandAlignment (P n) (P m) H ρ∧
      ∀x y,dist x y/K≤dist (H x) (H y)∧dist (H x) (H y)≤K*dist x y:=by
  classical
  let φ:ℕ→Option ι→ℂ→ℂ:=fun n=>pieCollar (P n).A (P n).B
  have hr:=hρ.trans hρr
  have hWo:=actual_pieAnn_open r
  have hρ':1/r<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hr)];simpa
  have hCW:sphere (0:ℂ) 1⊆pieAnn r:=fun z hz=>by rw[pieAnn,mem_setOf,mem_sphere_zero_iff_norm.1 hz];exact ⟨hρ',hr⟩
  obtain ⟨g,hConv,hg,hgi,hgd⟩:=actual_noncollapsed_disjoint_collar_normal_family hWo (actual_pieAnn_preconnected hr)
    (isCompact_sphere _ _) hCW hs φ hHol hInj hBound hBig hDis 𝒰
  let σ:ℝ:=(ρ+r)/2
  have hρσ:ρ<σ:=by dsimp[σ];linarith
  have hσr:σ<r:=by dsimp[σ];linarith
  have hVb:IsBounded (pieAnn σ):=(isBounded_ball (x:=(0:ℂ)) (r:=σ)).subset (fun z hz=>mem_ball_zero_iff.2 hz.2)
  have hVcl:closure (pieAnn σ)⊆pieAnn r:=
    (closure_minimal (t:=collarBand σ) (s:=pieAnn σ) (fun z hz=>⟨hz.1.le,hz.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))).trans
      (actual_collarBand_subset_ann (hρ.trans hρσ) hσr)
  have hEv:=actual_eventual_simultaneous_atlas_ambient hWo (actual_pieAnn_open σ) hVb hVcl
    (actual_collarBand_compact ρ) (actual_collarBand_subset_ann hρ hρσ) φ g 𝒰 hHol hg hgi hgd hConv
  obtain ⟨m,Hm,bm,hHm,hbm,hCm,hFm,hLm⟩:=hEv.exists
  let L:ℝ:=2^Fintype.card (Option ι)
  have hL:1≤L:=by dsimp[L];exact one_le_pow₀ (by norm_num)
  let K:ℝ:=max 2 (L*L)
  refine ⟨m,K,g,le_max_left _ _,hConv,hg,hgi,?_⟩
  filter_upwards[hEv] with n hn
  obtain ⟨Hn,bn,hHn,hbn,hCn,hFn,hLn⟩:=hn
  obtain ⟨bn',hHni,hbni,hLni⟩:=actual_QC_bilipschitz_inverse hHn (zero_lt_one.trans_le hL) hbn hLn
  let E:=Hn.symm.trans Hm
  obtain ⟨β,hE,hβ⟩:=actual_qc_comp_bound hHm hHni
  have hEβ:β.K≤K:=hβ.trans ((mul_le_mul hbm hbni (by linarith[bn'.one_le_K]) (by linarith)).trans (le_max_right _ _))
  have hLip:∀x y,dist x y/K≤dist (E x) (E y)∧dist (E x) (E y)≤K*dist x y:=by
    intro x y
    have h1:=hLni x y
    have h2:=hLm (Hn.symm x) (Hn.symm y)
    have hp:0<L:=zero_lt_one.trans_le hL
    have hProd:0<L*L:=mul_pos hp hp
    constructor
    · calc dist x y/K≤dist x y/(L*L):=div_le_div_of_nonneg_left dist_nonneg hProd (le_max_right _ _)
        _≤dist (E x) (E y):=by
          rw[←div_div]
          exact (div_le_div_of_nonneg_right h1.1 hp.le).trans h2.1
    · calc _≤L*dist (Hn.symm x) (Hn.symm y):=h2.2
        _≤L*(L*dist x y):=mul_le_mul_of_nonneg_left h1.2 hp.le
        _≤K*dist x y:=by rw[←mul_assoc];exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  obtain ⟨γ,hγ,hγK,_⟩:=actual_QC_bilipschitz_inverse (F:=E) hE (by dsimp[K];positivity) hEβ hLip
  have hBand:RoundBandAlignment (P n) (P m) E ρ:=actual_collarBand_alignment hρ _ _ E (by
    intro i w hw
    change Hm (Hn.symm (φ n i w))=φ m i w
    rw[←hCn i w hw,Hn.symm_apply_apply,hCm i w hw])
  exact ⟨E,β,γ,hE,hγ,hEβ,hγK,hBand,hLip⟩

end GeneralMultibrot.ActualB14PieceQc
