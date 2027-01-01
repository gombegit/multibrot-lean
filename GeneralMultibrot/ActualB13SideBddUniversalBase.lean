/-  Bp is an all-universal-lifts bound, not merely a metric
endpoint estimate. On the actual bounded open side piece, choose
ONE universal cover based at the literal outer mark and lift
every designated path from 0; this is exactly the Side.Bdd
quantifier arrangement. -/
module
public import GeneralMultibrot.ActualB10PhysicalSidePaths
public import GeneralMultibrot.ActualB13PhysicalChartPieceMargins
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalHyperbolic
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualB10BoundedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
local notation "𝔻"=>ball (0:ℂ) 1
set_option maxHeartbeats 3500000

theorem actual_Bp_family_common_based_universal
    {ι:Type*}{O:Set ℂ}{a:ℂ}{C:ℝ}(I:Set ι)(τ:ι→ℝ→ℂ)
    (hO:IsOpen O)(hOb:IsBounded O)(ha:a∈O)
    (hτ:∀κ∈I,Bp O C (τ κ)∧τ κ 0=a):
    ∃p:ℂ→ℂ,UnboundedCuspTheory.Univ O p∧p 0=a∧
      ∀κ∈I,∃f:ℝ→ℂ,Pth 𝔻 0 (f 1) f∧
        (∀t∈I₁,p (f t)=τ κ t)∧dd 0 (f 1)≤C:=by
  obtain ⟨p,hp,hp0⟩:=UnboundedPlaneCover.bounded_diskcover_any hO hOb ha
  have hU:UnboundedCuspTheory.Univ O p:=⟨hp.diff,hp.maps,hp.der,hp.lift⟩
  refine ⟨p,hU,hp0,?_⟩
  intro κ hκ
  obtain ⟨hB,h0⟩:=hτ κ hκ
  have hc:Continuous (fun t:unitInterval=>τ κ t):=
    hB.1.comp_continuous continuous_subtype_val (fun t=>t.2)
  have hpStart:p 0=τ κ 0:=hp0.trans h0.symm
  obtain ⟨f,hfc,hfm,hfe,hf0⟩:=hU.path_lift hO hc
    (fun t=>hB.2.1 t.2) (show ‖(0:ℂ)‖<1 by simp) hpStart
  let g:ℝ→ℂ:=fun t=>if ht:t∈I₁ then f ⟨t,ht⟩ else 0
  have hg(t:ℝ)(ht:t∈I₁):g t=f ⟨t,ht⟩:=dif_pos ht
  have hgc:ContinuousOn g I₁:=by
    apply continuousOn_iff_continuous_restrict.2
    exact hfc.congr (fun t=>(hg t t.2).symm)
  have hgm:MapsTo g I₁ 𝔻:=fun t ht=>mem_ball_zero_iff.2 (by rw[hg t ht];exact hfm ⟨t,ht⟩)
  have hge:∀t∈I₁,p (g t)=τ κ t:=fun t ht=>by rw[hg t ht];exact hfe ⟨t,ht⟩
  have hg0:g 0=0:=by rw[hg 0 zero_mem];exact hf0
  have hLift:LiftPath p (τ κ) g:=⟨hgc,hgm,hge⟩
  have hdd:=hB.2.2 p hU g hLift
  rw[hg0] at hdd
  exact ⟨g,⟨hgc,hgm,hg0,rfl⟩,hge,hdd⟩

def actualLiteralTauPiece {ι:Type*}(χ:ℂ≃ₜℂ)(χ':ι→ℂ≃ₜℂ)(Λ r:ℝ):Set ℂ:=
  {z|Λ*‖χ z‖<r∧∀i:ι,1/r<‖χ' i z‖}

def actualLiteralSigmaPiece {ι:Type*}(χ:ℂ≃ₜℂ)(a:ι→ℂ)(ρ:ι→ℝ)(Λ r:ℝ):Set ℂ:=
  {z|Λ*‖χ z‖<r∧∀i:ι,ρ i/r<‖z-a i‖}

theorem actual_literal_side_tau_based_piece {ι:Type*}[Finite ι](χ:ℂ≃ₜℂ)(χ':ι→ℂ≃ₜℂ)
    {Λ r:ℝ}(hΛ:0<Λ)(hr:1<r)
    (hNest:∀i z,‖χ' i z‖<r→Λ*‖χ z‖≤1/r):
    let O:=actualLiteralTauPiece χ χ' Λ r
    IsOpen O∧IsBounded O∧χ.symm ((1/Λ:ℝ):ℂ)∈O:=by
  intro O
  have hχ:Continuous (fun z:ℂ=>Λ*‖χ z‖):=continuous_const.mul χ.continuous.norm
  have he:O={z:ℂ|Λ*‖χ z‖<r}∩⋂i:ι,{z:ℂ|1/r<‖χ' i z‖}:=by
    ext z; simp[O,actualLiteralTauPiece]
  have hOpen:IsOpen O:=by
    rw[he]
    refine (isOpen_lt hχ continuous_const).inter ?_
    exact isOpen_iInter_of_finite (fun i=>isOpen_lt continuous_const (χ' i).continuous.norm)
  have hSub:O⊆χ.symm '' closedBall (0:ℂ) (r/Λ):=by
    intro z hz
    have h:‖χ z‖<r/Λ:=(lt_div_iff₀ hΛ).2 (by simpa only[mul_comm] using hz.1)
    exact ⟨χ z,mem_closedBall_zero_iff.2 h.le,χ.symm_apply_apply z⟩
  have hB:IsBounded O:=((isCompact_closedBall (0:ℂ) (r/Λ)).image χ.symm.continuous).isBounded.subset hSub
  have hStart:Λ*‖χ (χ.symm ((1/Λ:ℝ):ℂ))‖=1:=by
    rw[χ.apply_symm_apply,norm_real,Real.norm_of_nonneg (by positivity),mul_one_div_cancel hΛ.ne']
  refine ⟨hOpen,hB,⟨by rw[hStart];exact hr,?_⟩⟩
  intro i
  by_contra he'
  have hrInv:1/r<1:=by simpa using (one_div_lt_one_div_of_lt zero_lt_one hr)
  have hSmall:‖χ' i (χ.symm ((1/Λ:ℝ):ℂ))‖<r:=(le_of_not_gt he').trans_lt (hrInv.trans_le hr.le)
  have h:=hNest i _ hSmall
  rw[hStart] at h
  exact not_le_of_gt hrInv h

theorem actual_literal_side_sigma_based_piece {ι:Type*}[Finite ι](χ:ℂ≃ₜℂ)
    (a:ι→ℂ)(ρ:ι→ℝ){Λ r:ℝ}(hΛ:0<Λ)(hr:1<r)
    (hρ:∀i,0<ρ i)
    (hNest:∀i z,‖z-a i‖<r*ρ i→Λ*‖χ z‖≤1/r):
    let O:=actualLiteralSigmaPiece χ a ρ Λ r
    IsOpen O∧IsBounded O∧χ.symm ((1/Λ:ℝ):ℂ)∈O:=by
  intro O
  have hχ:Continuous (fun z:ℂ=>Λ*‖χ z‖):=continuous_const.mul χ.continuous.norm
  have he:O={z:ℂ|Λ*‖χ z‖<r}∩⋂i:ι,{z:ℂ|ρ i/r<‖z-a i‖}:=by
    ext z; simp[O,actualLiteralSigmaPiece]
  have hOpen:IsOpen O:=by
    rw[he]
    exact (isOpen_lt hχ continuous_const).inter (isOpen_iInter_of_finite
      (fun i=>isOpen_lt continuous_const (continuous_id.sub continuous_const).norm))
  have hSub:O⊆χ.symm '' closedBall (0:ℂ) (r/Λ):=by
    intro z hz
    have h:‖χ z‖<r/Λ:=(lt_div_iff₀ hΛ).2 (by simpa only[mul_comm] using hz.1)
    exact ⟨χ z,mem_closedBall_zero_iff.2 h.le,χ.symm_apply_apply z⟩
  have hB:IsBounded O:=((isCompact_closedBall (0:ℂ) (r/Λ)).image χ.symm.continuous).isBounded.subset hSub
  have hStart:Λ*‖χ (χ.symm ((1/Λ:ℝ):ℂ))‖=1:=by
    rw[χ.apply_symm_apply,norm_real,Real.norm_of_nonneg (by positivity),mul_one_div_cancel hΛ.ne']
  refine ⟨hOpen,hB,⟨by rw[hStart];exact hr,?_⟩⟩
  intro i
  by_contra he'
  have hSmall:ρ i/r<r*ρ i:=by
    calc
      ρ i/r<ρ i:=(div_lt_self (hρ i) hr)
      _≤r*ρ i:=by nlinarith[mul_nonneg (sub_nonneg.2 hr.le) (hρ i).le]
  have h:=hNest i _ ((le_of_not_gt he').trans_lt hSmall)
  rw[hStart] at h
  have hrInv:1/r<1:=by simpa using (one_div_lt_one_div_of_lt zero_lt_one hr)
  exact not_le_of_gt hrInv h

end GeneralMultibrot.ActualNormalizedFilledEnd
