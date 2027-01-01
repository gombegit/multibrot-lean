/- Exact boundary lift matching for the marked degree-d Blaschke
maps. The only possible discrepancy is one constant dth-root
phase, removable in the target collar parameter. -/
module
public import GeneralMultibrot.ActualAKLSExtendedBlaschke
public import GeneralMultibrot.PowerCovering

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedA2 GeneralMultibrot.ActualAKLSBlaschkeCollar
namespace GeneralMultibrot.ActualAKLSBlaschkeBoundaryLift
set_option maxHeartbeats 1900000

/-- Changing the unit dth-root phase of the collar changes its
reference angular origin by the inverse unit phase, while leaving
the actual Blaschke map unchanged. -/
lemma actual_marked_collar_phase_adjust {d:ℕ}{u η ζ:ℂ}(hη:η ≠ 0)(hζ:ζ ≠ 0)(w:ℂ):
    markedCollar d u (η/ζ) w=markedCollar d u η (w*ζ):=by
  have he:w/(η/ζ)=(w*ζ)/η:=by field_simp
  unfold markedCollar collarPowerRoot
  rw [he]

/-- The angular root correction is constant on the actual unit
circle for every continuous legal boundary lift. -/
theorem actual_boundary_lift_root_phase {d:ℕ}(hd:0 < d)
    {F G H J h:ℂ→ℂ}{A B:ℂ≃ₜℂ}
    (hA:A '' sphere (0:ℂ) 1=sphere 0 1)(hB:B '' sphere (0:ℂ) 1=sphere 0 1)
    (hJ:MapsTo J (sphere (0:ℂ) 1) (sphere 0 1))
    (hC:Continuous J)
    (hF:∀w∈sphere (0:ℂ) 1,F (A w)=w^d)
    (hG:∀w∈sphere (0:ℂ) 1,G (B w)=w^d)
    (hPow:∀w:ℂ,(J w)^d=H (w^d))
    (hh:ContinuousOn h (sphere (0:ℂ) 1))(hhM:MapsTo h (sphere (0:ℂ) 1) (sphere 0 1))
    (hLift:∀z∈sphere (0:ℂ) 1,G (h z)=H (F z)):
    ∃ζ:ℂ,ζ^d=1∧∀w∈sphere (0:ℂ) 1,h (A w)=B (ζ*J w):=by
  let S:=sphere (0:ℂ) 1
  let v:ℂ→ℂ:=fun w=>B.symm (h (A w))
  have hAm:MapsTo A S S:=by
    intro w hw
    change A w∈sphere (0:ℂ) 1
    rw [←hA]
    exact mem_image_of_mem _ hw
  have hBm:MapsTo B.symm S S:=by
    intro w hw
    obtain ⟨z,hz,he⟩:=show w∈B '' S from hB.symm ▸ hw
    rwa [←he,B.symm_apply_apply]
  have hv:MapsTo v S S:=hBm.comp (hhM.comp hAm)
  have hvc:ContinuousOn v S:=B.symm.continuous.continuousOn.comp
    (hh.comp A.continuous.continuousOn hAm) (mapsTo_univ _ _)
  have hvPow(w:ℂ)(hw:w∈S):(v w)^d=(J w)^d:=by
    rw [←hG _ (hv hw),show B (v w)=h (A w) from B.apply_symm_apply _,
      hLift _ (hAm hw),hF _ hw,hPow]
  let k:ℂ→ℂ:=fun w=>v w/J w
  have hJn(w:ℂ)(hw:w∈S):J w ≠ 0:=norm_ne_zero_iff.1 ((mem_sphere_zero_iff_norm.1 (hJ hw)).trans_ne one_ne_zero)
  have hkc:ContinuousOn k S:=hvc.div hC.continuousOn hJn
  let Z:={z:ℂ|z^d=1}
  have hZ:Z.Finite:=by
    have hFinite:=GeneralMultibrot.Levin.finite_preimage_finset (d:=d) hd (0:ℂ) (finite_singleton (1:ℂ))
    apply hFinite.subset
    intro z hz
    change criticalIter d 0 z=1
    change z^d=1 at hz
    simpa [criticalIter] using hz
  have hkM:MapsTo k S Z:=by
    intro w hw
    change (v w/J w)^d=1
    rw [div_pow,hvPow w hw,div_self (pow_ne_zero _ (hJn w hw))]
  have hSc:IsConnected S:=isConnected_sphere (by rw [Complex.rank_real_complex];norm_num) (0:ℂ) (by norm_num)
  let ζ:=k 1
  have h1:(1:ℂ)∈S:=mem_sphere_zero_iff_norm.2 (by simp)
  have hζ:ζ^d=1:=hkM h1
  refine ⟨ζ,hζ,?_⟩
  intro w hw
  have he:k w=ζ:=hSc.isPreconnected.constant_of_mapsTo hZ.isDiscrete hkc hkM hw h1
  have he' : v w=ζ*J w:=(div_eq_iff (hJn w hw)).1 he
  rw [←he']
  exact (B.apply_symm_apply (h (A w))).symm

end GeneralMultibrot.ActualAKLSBlaschkeBoundaryLift
