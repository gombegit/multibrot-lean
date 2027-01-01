/- True local QC germs of inverse universal-strip covering charts.
The local inverse is the specified actual continuous covering lift,
not an arbitrary chosen global inverse branch. -/
module
public import GeneralMultibrot.ActualPrimitiveSmoothGermPatch
public import GeneralMultibrot.RigidityLocalQC
public import GeneralMultibrot.CanonicalUniversalEnd
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualPrimitiveSmoothGermPatch
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
namespace GeneralMultibrot.ActualPrimitiveCoverLocalQCGerms
set_option maxHeartbeats 2200000

def HasLocalQC (f:ℂ→ℂ) (x:ℂ):Prop:=
  ∃g:ℂ→ℂ,∃b:NoWanderingDomains.BeltramiCoeff,
    NoWanderingDomains.IsQCAnalytic g b∧g=ᶠ[𝓝 x]f

/-- Local holomorphic noncritical charts admit true global QC germs. -/
theorem actual_holomorphic_local_QC {U:Set ℂ}(hU:IsOpen U){F:ℂ→ℂ}
    (hF:DifferentiableOn ℂ F U){x:ℂ}(hx:x∈U) (hD:deriv F x≠0):
    HasLocalQC F x:=by
  obtain ⟨g,hg,hEq⟩:=actual_holomorphic_germ_smooth_extension hU hF hx
  have hgD:DifferentiableAt ℂ g x:=(hF.differentiableAt (hU.mem_nhds hx)).congr_of_eventuallyEq hEq
  have hgd:deriv g x≠0:=by rw[hEq.deriv_eq];exact hD
  obtain ⟨r,q,hr,hq,hDq,hP⟩:=actual_real_smooth_complex_jet_patch hg hgD hgd
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨bH,hH⟩ := qc_smallPerturbation hq hDq
  obtain ⟨bA,hA⟩ := qc_affine (inv_ne_zero hrC) (-(r : ℂ)⁻¹*x)
  obtain ⟨bB,hB⟩ := qc_affine (mul_ne_zero hgd hrC) (g x)
  obtain ⟨bHA,hHA⟩ := qc_comp hH hA
  obtain ⟨bF,hG⟩ := qc_comp hB hHA
  refine ⟨_,bF,hG,?_⟩
  filter_upwards [Metric.ball_mem_nhds x hr,hEq] with z hz hEqz
  have hz' : ‖z-x‖ ≤ r := by rw [Metric.mem_ball,dist_eq_norm] at hz; exact hz.le
  have he := hP z hz'
  dsimp only [Function.comp_apply]
  have hAeq : (r : ℂ)⁻¹*z + -(r : ℂ)⁻¹*x = (z-x)/(r : ℂ) := by ring
  rw [hAeq,←hEqz]
  linear_combination he

theorem actual_local_QC_comp {F G:ℂ→ℂ}{x:ℂ}(hG:ContinuousAt G x)
    (h₁:HasLocalQC G x) (h₂:HasLocalQC F (G x)):HasLocalQC (F∘G) x:=by
  obtain ⟨g,b,hg,hEqg⟩:=h₁
  obtain ⟨f,a,hf,hEqf⟩:=h₂
  obtain ⟨β,hβ⟩:=qc_comp hf hg
  refine ⟨f∘g,β,hβ,?_⟩
  filter_upwards[hEqg,hG.eventually hEqf] with z hz hz'
  exact (congrArg f hz).trans hz'

/-- The actual selected lift inherits a genuine inverse QC germ
from the two charts and its exact local commuting square. -/
theorem actual_local_QC_lift {A G T:ℂ→ℂ}{x:ℂ}(hT:ContinuousAt T x)
    (hA:HasLocalQC A (T x)) (hG:HasLocalQC G x)
    (hEq:A∘T=ᶠ[𝓝 x]G):HasLocalQC T x:=by
  obtain ⟨a,b,ha,hEa⟩:=hA
  obtain ⟨g,c,hg,hEg⟩:=hG
  let H:=ha.1.1.homeomorph a
  obtain ⟨β,hβ⟩:=ha.inverse_isQCAnalytic
  obtain ⟨γ,hγ⟩:=qc_comp hβ hg
  refine ⟨⇑H.symm∘g,γ,hγ,?_⟩
  filter_upwards[hEq,hEg,hT.eventually hEa] with z hz he hA
  change H.symm (g z)=T z
  change A (T z)=G z at hz
  rw[he,←hz,←hA]
  exact H.symm_apply_apply (T z)

theorem actual_cover_inverse_local_QC_germs {Y Y':Set ℂ}{N N':Filter ℂ}
    {P Q F θ ξ:ℂ→ℂ}{h k:ℝ}
    (A:UniversalEnd Y N θ P h) (B:UniversalEnd Y' N' ξ Q k)
    (hLoc:∀w∈Y,HasLocalQC F w){R:ℂ→ℂ}
    (Rc:ContinuousOn R (S k)) (Rm:MapsTo R (S k) (S h))
    (Re:∀z∈S k,F (P (R z))=Q z):
    ∀z∈S k,HasLocalQC R z:=by
  intro z hz
  have hRc:=Rc.continuousAt ((isOpen_S k).mem_nhds hz)
  have hP:=actual_holomorphic_local_QC (isOpen_S h) A.af.diff (Rm hz) (A.af.deriv_ne _ (Rm hz))
  have hQ:=actual_holomorphic_local_QC (isOpen_S k) B.af.diff hz (B.af.deriv_ne _ hz)
  have hPRc:ContinuousAt (P∘R) z:=
    (A.af.diff.continuousOn.continuousAt ((isOpen_S h).mem_nhds (Rm hz))).comp hRc
  have hF:=hLoc _ (A.af.maps (Rm hz))
  have hU:HasLocalQC (P∘R) z:=actual_local_QC_lift hPRc hF hQ
    (eventually_of_mem ((isOpen_S k).mem_nhds hz) Re)
  exact actual_local_QC_lift hRc hP hU (Eventually.of_forall fun _=>rfl)
/-- Exact forward covering lift is also a local QC germ. -/
theorem actual_cover_forward_local_QC_germs {Y Y':Set ℂ}{N N':Filter ℂ}
    {P Q F θ ξ:ℂ→ℂ}{h k:ℝ}
    (A:UniversalEnd Y N θ P h) (B:UniversalEnd Y' N' ξ Q k)
    (hLoc:∀w∈Y,HasLocalQC F w){T:ℂ→ℂ}
    (Tc:ContinuousOn T (S h)) (Tm:MapsTo T (S h) (S k))
    (Te:∀z∈S h,Q (T z)=F (P z)):
    ∀z∈S h,HasLocalQC T z:=by
  intro z hz
  have hTc:=Tc.continuousAt ((isOpen_S h).mem_nhds hz)
  have hP:=actual_holomorphic_local_QC (isOpen_S h) A.af.diff hz (A.af.deriv_ne _ hz)
  have hQ:=actual_holomorphic_local_QC (isOpen_S k) B.af.diff (Tm hz) (B.af.deriv_ne _ (Tm hz))
  have hPc:=A.af.diff.continuousOn.continuousAt ((isOpen_S h).mem_nhds hz)
  have hFP:HasLocalQC (F∘P) z:=actual_local_QC_comp hPc hP (hLoc _ (A.af.maps hz))
  exact actual_local_QC_lift hTc hQ hFP
    (eventually_of_mem ((isOpen_S h).mem_nhds hz) Te)

end GeneralMultibrot.ActualPrimitiveCoverLocalQCGerms
