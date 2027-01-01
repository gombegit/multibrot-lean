/- The literal global peripheral annulus at any prescribed
actual full refined inverse component is obtained from the
complete finite original preimage family, not from a new
physical obstacle selection. -/
module
public import GeneralMultibrot.ActualDLCompleteRefinedPreimagePalette
public import GeneralMultibrot.UnboundedEquipotentialRiemann
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPhysicalFilledEndFamily GeneralMultibrot.UnboundedEquipotentialRiemann
namespace GeneralMultibrot.ActualDLPrescribedRefinedPreimageEnd
set_option maxHeartbeats 2000000

/-- True full preimage of the literal Green cap is another
bounded simply connected open disk, at the exact physical
potential scale. -/
theorem actual_full_preimage_green_cap_geometry {d t:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {H:ℝ}(hH:0<H):
    let V:={z:ℂ|greenPotential d c z<H}
    let U:=((criticalIter d c)^[t])⁻¹'V
    IsOpen U∧IsSimplyConnected U∧IsBounded U:=by
  dsimp only
  have hdR:0<(d:ℝ):=by positivity
  have he:((criticalIter d c)^[t])⁻¹'{z:ℂ|greenPotential d c z<H}=
    {z:ℂ|greenPotential d c z<H/(d:ℝ)^t}:=by
    ext z
    change greenPotential d c ((criticalIter d c)^[t] z)<H↔greenPotential d c z<H/(d:ℝ)^t
    rw[greenPotential_iterate d hd c z t]
    rw[lt_div_iff₀ (pow_pos hdR _),mul_comm]
  rw[he]
  exact actual_green_sublevel_properties hd hc (div_pos hH (pow_pos hdR _))

/-- The actual global end at a SPECIFIED physical inverse
component. Finite component exhaustion identifies its chosen
index, with no loss of regular endpoints or other holes. -/
theorem actual_prescribed_refined_preimage_end {d t q:ℕ}(hd:2≤d)(c:ℂ)
    (B:Fin q→Set ℂ)(hB:∀i,IsCompact (B i))(hBc:∀i,IsConnected (B i))
    (hBf:∀i,IsPreconnected (B i)ᶜ)(hBn:∀i,(B i).Nontrivial)
    (hBd:Pairwise fun i j=>Disjoint (B i) (B j))
    {V:Set ℂ}(hV:IsOpen V)(hUb:IsBounded (((criticalIter d c)^[t])⁻¹'V))
    (hUc:IsPreconnected (((criticalIter d c)^[t])⁻¹'V))(hBV:∀i,B i⊆V)
    {j:Fin q}{x:ℂ}(hx:((criticalIter d c)^[t]) x∈B j):
    let F:ℂ→ℂ:=(criticalIter d c)^[t]
    Nonempty (FilledEnd (F⁻¹'(V\⋃i,B i)) (connectedComponentIn (F⁻¹'B j) x)):=by
  classical
  dsimp only
  let F:ℂ→ℂ:=(criticalIter d c)^[t]
  choose b hb using fun i=>(hBn i).nonempty
  obtain ⟨m,K,idx,w,hKw,hK,hKd,hAll⟩:=actual_fine_island_family hd c t B b hB
    (fun i=>(hBc i).isPreconnected) hBf hBn hb (fun _ _ h=>hBd h)
  have hKU(i:Fin m):K i⊆F⁻¹'V:=by rw[(hKw i).2];exact (connectedComponentIn_subset _ _).trans (preimage_mono (hBV _))
  have hE:=actual_filled_end_family K (hV.preimage (return_continuous d c t)) hUb hUc hKU
    (fun i=>(hK i).1) (fun i=>(hK i).2.1) (fun i=>(hK i).2.2.1) (fun i=>(hK i).2.2.2) hKd
  have hEq:F⁻¹'V\⋃i,K i=F⁻¹'(V\⋃i,B i):=by rw[hAll];rfl
  rw[hEq] at hE
  have hxAll:x∈⋃i,K i:=hAll.symm ▸ show x∈F⁻¹'(⋃i,B i) from mem_iUnion.2 ⟨j,hx⟩
  obtain ⟨l,hl⟩:=mem_iUnion.1 hxAll
  have hidx:idx l=j:=by
    by_contra h
    have hFx:x∈F⁻¹'B (idx l):=connectedComponentIn_subset _ _ ((hKw l).2 ▸ hl)
    exact disjoint_left.1 (hBd h) hFx hx
  have he:K l=connectedComponentIn (F⁻¹'B j) x:=by
    rw[(hKw l).2,hidx]
    have hh:x∈connectedComponentIn (F⁻¹'B j) (w l):=by rw[←hidx,←(hKw l).2];exact hl
    exact connectedComponentIn_eq hh
  exact he ▸ hE l

end GeneralMultibrot.ActualDLPrescribedRefinedPreimageEnd
