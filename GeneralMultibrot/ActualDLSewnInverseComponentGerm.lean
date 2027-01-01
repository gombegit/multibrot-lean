/- True original selected inverse petal, in genuine sewn source
and target rings. The actual marked return is locally exactly the
conjugate via physical cap charts, while it need not be injective
or agree with that conjugacy globally. The exact local ordinary
degree is the selected physical regular fibre. -/
module
public import GeneralMultibrot.ActualDLInverseComponentGlobalGerm
public import GeneralMultibrot.ActualDLEmbeddedGlobalReturnGerm
public import GeneralMultibrot.ActualDLFilledLowReturnComparison
@[expose] public section
noncomputable section
open Set Topology Filter Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualDLInverseCollars GeneralMultibrot.ActualDLExactRelativeRingCover
open GeneralMultibrot.ActualDLThinInversePetalFamily GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualSelectedDiskCapture
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDLEmbeddedEndTransport GeneralMultibrot.ActualDLEmbeddedGlobalReturnGerm
namespace GeneralMultibrot.ActualDLSewnInverseComponentGerm
set_option maxHeartbeats 2000000

/-- Actual local physical conjugacy of a full marked return on a
neighborhood of any selected compact subpetal mapped into target
cap. No equality with the conjugate on global sewn source. -/
theorem actual_filled_return_local_comparison {Y Y' K L Q T:Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' L)
    {F:ℂ→ℂ}(hF:Continuous F){e:ℕ}(R:MarkedReturn A B F e)
    (hQK:Q⊆K)(hTL:T⊆L)(hQT:MapsTo F Q T):
    ∃X:Set ℂ,IsOpen X∧Q⊆X∧X⊆A.V∧∀z∈X,R.G (A.H z)=B.H (F z):=by
  let X₀:=A.V∩F⁻¹'B.V
  let X:=X₀∩(R.G∘A.H)⁻¹'(B.H ''B.V)
  have hX₀o:IsOpen X₀:=A.Vjordan.isOpen.inter (B.Vjordan.isOpen.preimage hF)
  have hGcont:ContinuousOn (R.G∘A.H) X₀:=R.diff.continuousOn.comp A.H.continuous.continuousOn
    (fun z hz=>A.HV (mem_image_of_mem _ hz.1))
  have hXo:IsOpen X:=hGcont.isOpen_inter_preimage hX₀o (B.H.isOpenMap _ B.Vjordan.isOpen)
  have hQG:∀z∈Q,R.G (A.H z)=B.H (F z):=by
    intro z hz
    have hzA:A.H z∈A.C:=A.HC ▸ mem_image_of_mem _ (hQK hz)
    have hzB:B.H (F z)∈B.C:=B.HC ▸ mem_image_of_mem _ (hTL (hQT hz))
    apply B.Qcap.injOn (R.cap hzA) hzB
    rw[R.rel _ (A.CD hzA),show A.Q (A.H z)=z from A.QH (A.KV (hQK hz)),show B.Q (B.H (F z))=F z from B.QH (B.KV (hTL (hQT hz)))]
  have hQX:Q⊆X:=by
    intro z hz
    refine ⟨⟨A.KV (hQK hz),B.KV (hTL (hQT hz))⟩,?_⟩
    change R.G (A.H z)∈B.H ''B.V
    rw[hQG z hz];exact mem_image_of_mem _ (B.KV (hTL (hQT hz)))
  refine ⟨X,hXo,hQX,fun _ hz=>hz.1.1,?_⟩
  intro z hz
  obtain ⟨w,hw,heq⟩:=hz.2
  change B.H w=R.G (A.H z) at heq
  have hQw:B.Q (B.H w)=w:=B.QH hw
  have hQz:A.Q (A.H z)=z:=A.QH hz.1.1
  have hRG:=R.rel (A.H z) (A.HV (mem_image_of_mem _ hz.1.1))
  rw[←heq,hQw,hQz] at hRG
  exact heq.symm.trans (congrArg B.H hRG)

/-- Actual selected inverse petal germ on arbitrary chosen sewn
rings, and true complement saturation of the selected whole tree.
The return degree is its literal regular compact fibre (not the
absolute polynomial degree). -/
theorem actual_sewn_inverse_component_global_germ {d t:ℕ}(hd:2≤d){c:ℂ}
    {Y Y' K L Q Q' W T:Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' L)
    {Dg:ℕ}(R:MarkedReturn A B ((criticalIter d c)^[t]) Dg)
    (hQ:IsCompact Q)(hQc:IsConnected Q)(hQf:IsPreconnected Qᶜ)(hQn:Q.Nontrivial)
    (hQ':IsCompact Q')(hQ'c:IsConnected Q')(hQ'f:IsPreconnected Q'ᶜ)(hQ'n:Q'.Nontrivial)
    (hQK:Q⊆K)(hQ'L:Q'⊆L)
    {x:ℂ}(hx:(criticalIter d c)^[t] x∈Q')(hComp:Q=connectedComponentIn (((criticalIter d c)^[t])⁻¹'Q') x)
    (C:RingCoordinates A.D (A.H ''Q))(D:RingCoordinates B.D (B.H ''Q'))
    {w:ℂ}(hw:w∈Q')(hwReg:w∉criticalValueSet d c t)
    (hWT:W⊆((criticalIter d c)^[t])⁻¹'T):
    let F:=(criticalIter d c)^[t]
    let e:ℕ:={z:ℂ|z∈Q∧F z=w}.ncard
    0<e∧∃X:Set ℂ,IsOpen X∧(A.H ''Q)⊆X∧
      (∀z∈(A.H ''W)\(A.H ''Q),z∈X\(A.H ''Q)→R.G z∈(B.H ''T)\(B.H ''Q'))∧
      ∃μ:ℝ→ℝ,Continuous μ∧StrictMono μ∧Surjective μ∧(∀x,μ (x+1)=μ x+(e:ℝ))∧
      ∃L':ℂ→ℂ,∀x:ℝ,Tendsto L' (𝓝[S C.h] (x:ℂ)) (𝓝[S D.h] (μ x:ℂ))∧
        (∀ᶠ z in 𝓝[S C.h] (x:ℂ),D.P (L' z)=R.G (C.P z)):=by
  let F:ℂ→ℂ:=(criticalIter d c)^[t]
  let e:ℕ:={z:ℂ|z∈Q∧F z=w}.ncard
  have hQmap:MapsTo F Q Q' :=fun z hz=>(connectedComponentIn_subset (F⁻¹'Q') x) (hComp ▸ hz)
  obtain ⟨X₁,hX₁,hQX₁,hX₁V,hLoc⟩:=actual_filled_return_local_comparison A B (return_continuous d c t) R hQK hQ'L hQmap
  have hOnto:F ''Q=Q':=by rw[hComp];exact actual_iterate_full_component_surj hd c hQ' hQ'c hQ'f hQ'n t x hx
  obtain ⟨z,hz,he⟩:=hOnto.symm ▸ hw
  have hFin:{z:ℂ|z∈Q∧F z=w}.Finite:=(actual_iterate_fiber_finite hd c w t).subset (fun _ hz=>hz.2)
  have hePos:0<e:=(Set.ncard_pos hFin).mpr ⟨z,hz,he⟩
  obtain ⟨I₀⟩:=actual_inverse_collar_exists hd c hQ' hQ'c.isPreconnected hQ'f hQ'n hx hX₁ B.Vjordan.isOpen
    (hComp ▸ hQX₁) (hQ'L.trans B.KV)
  let I:InverseCollar d t c Q Q' X₁ B.V:=hComp.symm ▸ I₀
  obtain ⟨A₀⟩:=actual_ring_coordinates_exists I.openU I.simplyU I.boundedU hQ hQc.isPreconnected hQf hQn I.containsK
  obtain ⟨B₀⟩:=actual_ring_coordinates_exists I.openV I.simplyV I.boundedV hQ' hQ'c.isPreconnected hQ'f hQ'n I.containsL
  obtain ⟨Ret⟩:=actual_inverse_collar_wave_return hd I hQ hQ' A₀ B₀ hePos hw hwReg rfl
  have hUV:I.U⊆A.V:=I.subU.trans hX₁V
  obtain ⟨Es⟩:=actual_embedded_local_end_transport I.openU I.containsK A₀ C (A.Hdiff.mono hUV)
    A.H.injective.injOn rfl ((image_mono hUV).trans A.HV)
  obtain ⟨Et⟩:=actual_embedded_local_end_transport I.openV I.containsL B₀ D (B.Hdiff.mono I.subV)
    B.H.injective.injOn rfl ((image_mono I.subV).trans B.HV)
  have hConj:∀z∈I.U\Q,B.H (F z)=R.G (A.H z):=fun z hz=>(hLoc z (I.subU hz.1)).symm
  obtain ⟨μ,hμc,hμm,hμs,hμp,_,L',hLL⟩:=actual_embedded_global_return_germ I.containsK A₀ C B₀ D Es Et
    A.H.injective.injOn rfl (A.H.isOpenMap _ I.openU) Ret.Fm Ret.Fe hConj hePos Ret.νc Ret.νm Ret.νp Ret.νL
  let X:=A.H ''I.U
  have hX:IsOpen X:=A.H.isOpenMap _ I.openU
  have hQX:A.H ''Q⊆X:=image_mono I.containsK
  have hMap:∀z∈(A.H ''W)\(A.H ''Q),z∈X\(A.H ''Q)→R.G z∈(B.H ''T)\(B.H ''Q'):=by
    intro z hz hzX
    obtain ⟨u,hu,rfl⟩:=hz.1
    obtain ⟨v,hv,hve⟩:=hzX.1
    have huU:u∈I.U:=A.H.injective hve ▸ hv
    have huQ:u∉Q:=fun h=>hz.2 (mem_image_of_mem _ h)
    have hF:=actual_inverse_collar_tree_complement I hWT u ⟨hu,huQ⟩ ⟨huU,huQ⟩
    rw[hLoc _ (I.subU huU)]
    exact ⟨mem_image_of_mem _ hF.1,by rintro ⟨w,hw,he⟩;exact hF.2 (B.H.injective he ▸ hw)⟩
  exact ⟨hePos,X,hX,hQX,hMap,μ,hμc,hμm,hμs,hμp,L',hLL⟩

end GeneralMultibrot.ActualDLSewnInverseComponentGerm
