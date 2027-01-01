/- Each actual original unsmoothed inverse compact end of the corrected
finite return has its genuine smooth real universal strip comparison
to the SAME target peripheral mark, with exact signed physical degree.
Local finiteness and confinement come from actual closed components. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoOriginalCoreComponents
public import GeneralMultibrot.ActualPrimitivePseudoSourceContours
public import GeneralMultibrot.ActualPrimitiveSmoothCoverQR
public import GeneralMultibrot.ActualPrimitiveSmoothHorizonDerivatives
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualPrimitivePseudoMarkedTower
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoRegularCover
open GeneralMultibrot.ActualPrimitivePseudoDiskFibers GeneralMultibrot.ActualPrimitivePseudoCoreParts
open GeneralMultibrot.ActualPrimitivePseudoOriginalCoreComponents GeneralMultibrot.ActualPrimitivePseudoSourceContours
open GeneralMultibrot.ActualPrimitiveSmoothCoverQR GeneralMultibrot.ActualPrimitiveSmoothHorizonDerivatives
open GeneralMultibrot.ActualPrimitiveConfinedDegrees GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.ActualPrimitivePseudoQR GeneralMultibrot.ActualPrimitiveMarkedHoleChart
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalQuadCore
namespace GeneralMultibrot.ActualPrimitivePseudoOriginalEndModels
set_option autoImplicit false
set_option maxHeartbeats 4200000

structure PseudoEndModel (X K:Set ℂ)(Q G:ℂ→ℂ)(k Λ:ℝ)(m:ℕ) where
  P:ℂ→ℂ
  h:ℝ
  θ:ℂ→ℂ
  source:UniversalEnd X (𝓝ˢ K) θ P h
  e:ℤ
  T:ℂ→ℂ
  R:ℂ→ℂ
  degree:e=(m:ℤ)∨e=-(m:ℤ)
  pos:0<m
  Td:ContDiffOn ℝ 1 T (S h)
  Rd:ContDiffOn ℝ 1 R (S k)
  TQR:∀z∈S h,QR Λ (fderiv ℝ T z)
  RQR:∀z∈S k,QR Λ (fderiv ℝ R z)
  Tm:MapsTo T (S h) (S k)
  Rm:MapsTo R (S k) (S h)
  comm:∀z∈S h,Q (T z)=G (P z)
  revComm:∀z∈S k,G (P (R z))=Q z
  RT:∀z∈S h,R (T z)=z
  TR:∀z∈S k,T (R z)=z
  deck:∀z∈S h,T (z+1)=T z+e
  low:∀η>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<η
  revLow:∀η>0,∃δ>0,∀z∈S k,z.im<δ→(R z).im<η

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:ℕ→PseudoMarked d p c φ}
local notation "F"=>(criticalIter d c∘φ)
local notation "n"=>τ*p
local notation "G"=>F^[n]

theorem actual_all_pseudo_original_end_models (R:RefiningPseudoMarks M)(hd:2≤d)(hp:2≤p)
    (O:Outer (M 0))(hJ:∀i,TauCeti.IsJordanDomain ((M 0).B i))
    (hClosed:Pairwise (Disjoint on fun i=>closure ((M 0).B i)))
    (hSub:∀i,closure ((M 0).B i)⊆O.U)
    {K:Fin p→Set ℂ}(hK:∀i:ZMod p,(M 0).K i=K (phase i))
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain O.U K) (physicalF O.U K) P h)(D:PhysicalHoles O.U K)
    {θ:Fin p→ℂ→ℂ}(A:∀i,UniversalEnd (physicalDomain O.U K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)))
    {Λ:ℝ}(hΛ:0<Λ)(hG:ContDiff ℝ 1 G)
    (hDer:∀z,G z∉actualPseudoValues F n→∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt G (E:ℂ→L[ℝ]ℂ) z∧QR Λ (E:ℂ→L[ℝ]ℂ)):
    ∀Y:(M 0).level n,
      Nonempty (PseudoEndModel (G⁻¹' physicalDomain O.U K) (pseudoOriginalCore Y)
        (P (some (phase ((M 0).over Y)))) G (h (some (phase ((M 0).over Y)))) Λ (((M 0).actualTower hd).deg d n Y)):=by
  let V:=physicalDomain O.U K
  let X:=G⁻¹'V
  have hKV:(⋃i:Fin p,K i)=⋃i:ZMod p,(M 0).K i:=by
    ext z;constructor
    · intro hz
      obtain ⟨j,hz⟩:=mem_iUnion.1 hz
      let i:=ZMod.finEquiv p j
      exact mem_iUnion.2 ⟨i,by rw[hK i];simpa[i,phase] using hz⟩
    · intro hz
      obtain ⟨i,hz⟩:=mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨phase i,(hK i)▸hz⟩
  have hReg:V⊆(actualPseudoValues F n)ᶜ:=by
    intro z hz hv
    obtain ⟨m,hm,hmz⟩:=hv
    have hMem:F^[m] 0∈(M 0).K (m:ZMod p):=by
      simpa only[zero_add] using (M 0).core_iter m 0 (M 0).zero
    exact hz.2 (hKV.symm ▸ mem_iUnion.2 ⟨(m:ZMod p),hmz ▸ hMem⟩)
  obtain ⟨q,e,P₀,h₀,L,H₀,Ex,hProp,hEq⟩:=actual_pseudo_original_source_end_system (τ:=τ) R O hd hp hJ hClosed hSub
  have hX:physicalDomain (G⁻¹'O.U) (fun i:Fin q=>pseudoOriginalCore (e i))=X:=by
    rw[hEq]
    change _=G⁻¹'V
    unfold V physicalDomain
    rw[hKV]
  obtain ⟨hUo,hUc,hUb,hUf⟩:=actual_pseudo_full_preimage_geometry hd (M 0).φ0 O.Uopen O.Uconn O.Ubounded O.Ufull n
    (fun z hz=>by obtain ⟨k,hk,rfl⟩:=hz;exact crit_in_outer O k)
  have hUnb:¬IsBounded (G⁻¹'O.U)ᶜ:=fun h=>NormedSpace.unbounded_univ ℝ ℂ (by simpa only[union_compl_self] using hUb.union h)
  have hUH:TauCeti.filledHull (G⁻¹'O.U)=G⁻¹'O.U:=TauCeti.filledHull_eq_self hUf hUnb
  have hUs:=TauCeti.isSimplyConnected_of_filledHull_subset hUo hUc hUH.le
  have hXo:IsOpen X:=D.openDomain.preimage hG.continuous
  have hXb:IsBounded X:=hUb.subset (preimage_mono sdiff_subset)
  have hXc:IsPreconnected X:=by
    rw[←hX]
    exact physical_domain_preconnected L hUs (fun i=>(hProp i).1) (fun i=>(hProp i).2.1) (fun i=>(hProp i).2.2)
  have hCov:IsCoveringMap (fun z:X=>(⟨G z,z.2⟩:V)):=
    ((actual_pseudo_regular_cover (by omega:0<d) O.qc (M 0).φ0 n).mono hReg).isCoveringMap_restrictPreimage
  intro Y
  let j:=(M 0).over Y
  let KY:=pseudoOriginalCore Y
  let m:=((M 0).actualTower hd).deg d n Y
  obtain ⟨hKC,hKconn,hKfull,hKnon,hKImg⟩:=actual_pseudo_original_inverse_core R hd Y
  obtain ⟨ψ,η,E⟩:=exterior_pair_exists hKC hKconn hKfull hKnon
  have hXY:X⊆KYᶜ:=by
    intro z hz hk
    exact hz.2 (mem_iUnion.2 ⟨phase j,(hK j) ▸ hk.2⟩)
  have hImg:MapsTo G Y.val ((M 0).B j):=by
    intro z hz
    rw[←((M 0).actual_over_iff hd Y j).1 rfl]
    exact mem_image_of_mem _ hz
  have hNear:Y.val\KY⊆X:=by
    intro z hz
    refine ⟨O.inside j (hImg hz.1),?_⟩
    rw[hKV]
    intro hv
    obtain ⟨i,hi⟩:=mem_iUnion.1 hv
    have hB:G z∈(M 0).B i:=(M 0).Ksub i hi
    have he:i=j:=by by_contra hn;exact disjoint_left.1 ((M 0).Bdisj hn) hB (hImg hz.1)
    have hi':G z∈(M 0).K j:=he ▸ hi
    exact hz.2 ⟨hz.1,hi'⟩
  obtain ⟨Q,k,B,_⟩:=actual_marked_hole_chart E hKC hKfull hXo hXb hXc hXY
    ⟨Y.val,((M 0).level_geometry hd n Y).1,inter_subset_left,hNear⟩
  have hConf:closure Y.val∩G⁻¹'(M 0).K j⊆KY:=by
    intro z hz
    refine ⟨?_,hz.2⟩
    by_contra hNot
    have hf:z∈frontier Y.val:=by
      rw[frontier,((M 0).level_geometry hd n Y).1.interior_eq]
      exact ⟨hz.1,hNot⟩
    have hGF:=actual_pseudo_level_frontier_image hd Y z hf
    rw[frontier,((M 0).Bopen j).interior_eq] at hGF
    exact hGF.2 ((M 0).Ksub j hz.2)
  have hm:0<m:=by
    obtain ⟨r,hr,he⟩:=((M 0).actualTower hd).exists_deg_eq d n (by omega:0<p) n (Nat.le_mul_of_pos_right _ (by omega)) Y
    rw[show m=((M 0).actualTower hd).deg d n Y from rfl,he]
    exact pow_pos (by omega) _
  have hLocal:LocalDegree G KY ((M 0).K j) (actualPseudoValues F n) m:=by
    refine ⟨Y.val,(M 0).B j,((M 0).level_geometry hd n Y).1,((M 0).level_geometry hd n Y).2.1,
      (M 0).Bopen j,inter_subset_left,(M 0).Ksub j,hConf,?_⟩
    intro y hy
    obtain ⟨i,x,hx,hY⟩:=Y.property
    have hEq:j=i:=((M 0).actual_over_iff hd Y i).2 (by rw[hY];exact (M 0).actual_iterate_component_onto hd n i x hx)
    have he:Nat.card {z:ℂ//z∈Y.val∧G z=y}=
      Nat.card {z:ℂ//z∈connectedComponentIn ((M 0).pre n i) x∧G z=y}:=
      Nat.card_congr (Equiv.subtypeEquivRight (fun _=>by rw[hY]))
    change Nat.card {z:ℂ//z∈Y.val∧G z=y}=m
    rw[he,actual_marked_regular_component_fiber (M 0) hd n i x hx (show y∈(M 0).B i from hEq ▸ hy.1) hy.2]
    congr 1
    exact Subtype.ext hY.symm
  have hA:UniversalEnd V (𝓝ˢ ((M 0).K j)) (θ (phase j)) (P (some (phase j))) (h (some (phase j))):=by
    rw[hK]
    exact A _
  obtain ⟨s,T,U,he,Tc,Uc,TQR,UQR,Tm,Um,Te,Ue,hRT,hTR,hDeck,hLow,hRevLow⟩:=
    actual_smooth_confined_degree_strips hΛ B hA hXo D.openDomain hG.continuous hG.contDiffOn
      (fun z hz=>hz) rfl (fun z hz=>hDer z (hReg hz)) hCov
      (fun z hz=>hKImg ▸ mem_image_of_mem _ hz) (disjoint_left.2 (fun _ hz hv=>hReg hz hv)) hm hLocal
  exact ⟨⟨Q,k,η,B,s,T,U,he,hm,Tc,Uc,TQR,UQR,Tm,Um,Te,Ue,hRT,hTR,hDeck,hLow,hRevLow⟩⟩
end GeneralMultibrot.ActualPrimitivePseudoOriginalEndModels
