/- Actual finite regular frame of the corrected map, with all measured
physical area data and exact factor cardinal determined by its own
monodromy group. This uses the true finite corrected covering only;
no conformal straightening of the altered global dynamics is assumed. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoMarkedCover
public import GeneralMultibrot.ActualPrimitivePseudoPhysicalFrameArea
public import GeneralMultibrot.ActualPrimitivePseudoFiniteFactorCover
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoRegularCover
open GeneralMultibrot.ActualPrimitivePseudoCoreParts
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.ActualPrimitivePseudoPhysicalFactorCover GeneralMultibrot.ActualPrimitivePseudoPhysicalFrameArea
open GeneralMultibrot.GaloisMeasure GeneralMultibrot.GaloisFrameCover
namespace GeneralMultibrot.ActualPrimitivePseudoGaloisFrame
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option Elab.async false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:PseudoMarked d p c φ}(O:Outer M)(hd:2≤d)
local notation "n"=>τ*p
local notation "F"=>(criticalIter d c∘φ)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) O
local notation "π₀"=>π (τ:=τ) O
local notation "baseX"=>commonPoint (τ:=τ) O

lemma targetOpen:IsOpen X₀:=O.Uopen.sdiff ((finite_Icc 1 n).image (fun k:ℕ=>F^[k] 0)).isClosed
include hd in
lemma sourceOpen:IsOpen E₀:=(targetOpen O).preimage (PseudoMarked.iterate_proper (c:=c) (φ:=φ) hd n).continuous

include hd in
theorem actual_regular_fiber_finite (x:X₀):(π₀⁻¹'{x}).Finite:=by
  let T:Set ℂ:={z|F^[n] z=(x:ℂ)}
  have hf:T.Finite:=actual_pseudo_finite_for_parts (c:=c) (φ:=φ) (by omega:0<d) n (finite_singleton _)
  letI:=hf.to_subtype
  let q:↥(π₀⁻¹'{x})→T:=fun z=>⟨(z.val:ℂ),congrArg Subtype.val z.property⟩
  letI:Finite (π₀⁻¹'{x}):=Finite.of_injective q (fun a b he=>Subtype.ext (Subtype.ext (congrArg (fun w:T=>w.val) he)))
  exact Set.toFinite _

variable {m:ℕ}(u:Fin (m+1)≃↥(Sheet (τ:=τ) O))
local notation "S"=>↥(Regular (P:=π₀) (x₀:=baseX) (m:=m) u)

def physicalProjection (z:S):ℂ:=Subtype.val (projection (P:=π₀) (x₀:=baseX) (m:=m) u z)

structure FrameData where
  [polish:PolishSpace S]
  [mS:MeasurableSpace S]
  [borelS:BorelSpace S]
  Fcov:IsCoveringMap (factor (P:=π₀) (x₀:=baseX) (m:=m) u)
  Fproper:IsProperMap (factor (P:=π₀) (x₀:=baseX) (m:=m) u)
  projCover:IsCoveringMap (projection (P:=π₀) (x₀:=baseX) (m:=m) u)
  Gcont:Continuous (physicalProjection O u)
  Glocal:∀z:S,∃V∈𝓝 z,InjOn (physicalProjection O u) V
  comm:∀z:S,physicalProjection O u z=F^[n] (Subtype.val (factor (P:=π₀) (x₀:=baseX) (m:=m) u z))
  AS:Measure S
  area:∀B,MeasurableSet B→AS B=∫⁻y:ℂ,((B∩(physicalProjection O u)⁻¹'{y}).encard:ℝ≥0∞)
  push:Measure.map (physicalProjection O u) AS=(Nat.card (globalGroup (τ:=τ) O hd):ℝ≥0∞) • (volume:Measure ℂ).restrict X₀
  factorDegree:∀z:E₀,Nat.card (factor (P:=π₀) (x₀:=baseX) (m:=m) u ⁻¹'{z})=Nat.card (MulAction.stabilizer (globalGroup (τ:=τ) O hd) (u 0))
  factorFin:∀z:E₀,(factor (P:=π₀) (x₀:=baseX) (m:=m) u ⁻¹'{z}).Finite
  frameFin:∀y:X₀,(projection (P:=π₀) (x₀:=baseX) (m:=m) u ⁻¹'{y}).Finite
-- Use the three retained instance fields explicitly in consumers.

theorem actual_pseudo_galois_frame_data:Nonempty (FrameData O hd u):=by
  have hX:IsOpen X₀:=targetOpen O
  have hE:IsOpen E₀:=sourceOpen O hd
  letI:PolishSpace E₀:=hE.polishSpace
  letI:LocallyPathConnectedSpace X₀:=hX.locallyPathConnectedSpace
  letI:PathConnectedSpace X₀:=XpathConnected (τ:=τ) O
  letI:PathConnectedSpace E₀:=EpathConnected (τ:=τ) O hd
  let hp:=covered (τ:=τ) O hd
  let hcov:=projection_cover hp u
  letI:PolishSpace S:=regular_frame_component_polish hp (baseFrame u : Frame π₀ m)
  letI:MeasurableSpace S:=borel S
  letI:BorelSpace S:=⟨rfl⟩
  have hFinite:∀x:X₀,(π₀⁻¹'{x}).Finite:=actual_regular_fiber_finite O hd
  have hFrame:∀x:X₀,(projection (P:=π₀) (x₀:=baseX) (m:=m) u ⁻¹'{x}).Finite:=actual_regular_frame_finite u hFinite
  obtain ⟨hPr,hCov⟩:=actual_regular_factor_covering hp u hFinite
  have hFact:∀z:E₀,(factor (P:=π₀) (x₀:=baseX) (m:=m) u ⁻¹'{z}).Finite:=fun z=>(hFrame (π₀ z)).subset (fun w hw=>congrArg π₀ (mem_singleton_iff.1 hw))
  letI:Finite (projection (P:=π₀) (x₀:=baseX) (m:=m) u ⁻¹'{baseX}):=(hFrame baseX).to_subtype
  let AS:Measure S:=physicalArea hcov
  have he:=actual_physical_frame_area_push hX hcov baseX
  have hCard:Nat.card (projection (P:=π₀) (x₀:=baseX) (m:=m) u ⁻¹'{baseX})=Nat.card (globalGroup (τ:=τ) O hd):=(Nat.card_congr (baseRegEquiv hp u)).symm
  rw[hCard] at he
  refine ⟨{ polish := inferInstance
            mS := inferInstance
            borelS := inferInstance
            Fcov := hCov
            Fproper := hPr
            projCover := hcov
            Gcont := continuous_subtype_val.comp hcov.continuous
            Glocal := actual_physical_projection_locally_injective hcov
            comm := fun z=>rfl
            AS := AS
            area := fun B hB=>actual_physical_frame_area_apply hX hcov hB
            push := he
            factorDegree := factor_degree hp u
            factorFin := hFact
            frameFin := hFrame }⟩
end GeneralMultibrot.ActualPrimitivePseudoGaloisFrame
