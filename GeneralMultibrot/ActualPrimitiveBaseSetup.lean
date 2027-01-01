/- Actual primitive finite-contour setup, literal fine source and retained
Base construction from one physical canonical diagram. No Galois Cover
hypothesis is asserted here. -/
module
public import GeneralMultibrot.ActualPrimitiveDiagramSetupChain
public import GeneralMultibrot.ActualPrimitiveMeasuredSourceProvider
public import GeneralMultibrot.ActualPrimitiveGapProjectionChain
public import GeneralMultibrot.ActualPrimitiveMeasuredMetrics
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped ENNReal Classical Finset
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.PrimitiveActualCycleDiagram GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveOriginalCoreComponents
open GeneralMultibrot.ActualPrimitiveRefiningAllContours GeneralMultibrot.ActualPrimitiveOriginalEndModelAssembly
open GeneralMultibrot.ActualPrimitiveOriginalEndModels GeneralMultibrot.ActualPrimitiveUniformFineSetup
open GeneralMultibrot.ActualPrimitiveThinSourceHoles GeneralMultibrot.ActualPrimitiveClosedSourceArch
open GeneralMultibrot.ActualPrimitiveEndCompactness GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitiveTrimmedTargetClasses GeneralMultibrot.ActualPrimitiveSourceContours
open GeneralMultibrot.ActualPrimitiveMeasuredWalkProvider GeneralMultibrot.ActualPrimitiveMeasuredMetrics
open GeneralMultibrot.ActualPrimitiveLiteralProjection GeneralMultibrot.ActualPrimitiveWalkBaseAssembly
open GeneralMultibrot.ActualPrimitiveWalkBaseData GeneralMultibrot.ActualPrimitiveFullBaseAssembly
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveWalkLossFull GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk
open GeneralMultibrot.ActualPrimitiveGapFlowLength GeneralMultibrot.PrimitiveActualBaseMonodromy
open GeneralMultibrot.ActualPrimitiveProperLiftClasses GeneralMultibrot.ActualPrimitiveProjectedGapExclusion
open GeneralMultibrot.ActualPrimitiveAllEndTests GeneralMultibrot.ActualPrimitiveMarkedGapLength
namespace GeneralMultibrot.ActualPrimitiveBaseSetup
set_option maxHeartbeats 6500000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}
local notation "N₀"=>τ*p
local notation "F₀"=>(criticalIter d c)^[N₀]

/-- Choose the identical physical ambient set as a definitional
outer mark, while retaining all genuine topological witnesses. -/
def outerFixed {M:Marked d p c}(O:Outer M)(U:Set ℂ)(hU:O.U=U):Outer M where
  U:=U
  Uopen:=hU ▸ O.Uopen
  Ubounded:=hU ▸ O.Ubounded
  Uconn:=hU ▸ O.Uconn
  Ufull:=hU ▸ O.Ufull
  inside:=fun i=>hU ▸ O.inside i

variable (hd:2≤d)(hp:2≤p)(hc:c∈multibrotSet d){U:Set ℂ}{K:Fin p→Set ℂ}
variable (hU:U={z:ℂ|greenPotential d c z<1})
variable (M:PolynomialPhaseNeighborhoods d p c U K)(C:PhysicalHoles U K)(hUb:IsBounded U)(hUs:IsSimplyConnected U)
variable (hConn:∀i,IsPreconnected (K i))(hFull:∀i,IsPreconnected (K i)ᶜ)(hNon:∀i,(K i).Nontrivial)
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}(H:Sys (physicalDomain U K) (physicalF U K) P h)
variable {φ θ:Fin p→ℂ→ℂ}(hExt:∀i,ExteriorPair (K i) (φ i) (θ i))
variable (hUEnd:∀i,UniversalEnd (physicalDomain U K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)))
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable {m:ℕ}{a:Fin m→Arc P h}(D:MeasuredCanonicalFamily H a)
variable {w Wout Cerr:ℝ}(A:Arcs p 1 w Wout Cerr)(b:A.Arc→Arc P h)
variable (hneq:∀α β,α≠β→¬(b α).Eqv (b β))(hWt:∀α,A.X α=(b α).wid-2)
    (hB:∀α,(b α).e=some (phase (A.asrc α)))(hB1:∀α,(b α).f=some (phase (A.atgt α)))
    (hLw:∀i,A.lw i=1/h (some (phase i)))(hWidth:∀i,w/(d:ℝ)≤A.lw i)
    (hMass:A.horiz=∑j,if (a j).e=none∨(a j).f=none then 0 else D.X j)

include M C hd hp hc hU hUb hUs hConn hFull hNon hExt hUEnd Ex hneq hWt hB hB1 hLw hWidth hMass in
/-- The actual canonical physical diagram admits a measured retained
Base and its primitive leaf-extra. All fine contours, regular
polynomial source holes, sheet counts, leaf mass, and physical energy
metrics are constructed. The canonical Arc width data are unchanged. -/
theorem actual_base_from_physical_diagram {D₀:ℕ}(hD:d^τ≤D₀):
    ∃B:Base p τ D₀ 1 w Wout Cerr,B.toArcs=A∧Nonempty (PrimitiveLeafExtra d B):=by
  classical
  let y:Fin p→ℝ:=fun i=>h (some i)/4
  have hy(i:Fin p):0<y i∧y i<h (some i)/2:=by dsimp [y];constructor<;>linarith [H.pos (some i)]
  obtain ⟨Tm,Out,hOut,R,hTm,hCsub,hCdis⟩:=actual_refining_all_marked_contours M C hUb hUs hConn hFull hNon H hExt hUEnd y hy
  let Om:∀k,Outer (Tm k):=fun k=>outerFixed (Out k) U (hOut k)
  letI:Finite ((Tm 0).level N₀):=actual_level_finite (τ:=τ) (Om 0) hd
  letI:Fintype ((Tm 0).level N₀):=Fintype.ofFinite _
  have hOriginal:=actual_all_original_end_models (τ:=τ) R hd hc hp (Om 0) hU
    (fun i=>(hTm 0 i).2.1) (hCdis 0) (hCsub 0) (fun i=>(hTm 0 i).1) H C hUEnd
  let DM:∀Y:(Tm 0).level N₀,EndModel (F₀ ⁻¹' physicalDomain U K) (originalCore (M:=Tm) (τ:=τ) Y)
    (P (some (phase (ov Y)))) F₀ (h (some (phase (ov Y)))) (((Tm 0).actualTower hd).deg d N₀ Y):=fun Y=>(hOriginal Y).some
  obtain ⟨L,Lsmall,hL,l,r,ε,δ,hδ,hδH,hδE,hJ,hFar,hMid,η,hη,hη1,hηCost,O,hO,hSeeds,k,hk,hkSmall,hRef⟩:=
    actual_uniform_final_fine_setup (τ:=τ) R hd C H Ex A b hneq hWt hB hLw DM y (fun i=>(hy i).1)
  let z:Fin p→ℝ:=fun i=>y i/((k:ℝ)+1)
  have hz(i:Fin p):0<z i:=div_pos (hy i).1 (by positivity)
  have hzL(i:Fin p):z i<L.k (some i)/2:=(hkSmall i).trans_le (min_le_left _ _)
  have hzS(i:Fin p):z i<Lsmall.k (some i):=(hkSmall i).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hzη(i:Fin p):z i<η*h (some i):=(hkSmall i).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let r₀:Option (Fin p)→ℝ:=cut z
  have hr₀(i:Option (Fin p)):0≤r₀ i∧r₀ i<L.k i/2:=by cases i with|none=>exact ⟨le_rfl,half_pos (L.pos _)⟩|some i=>exact ⟨(hz i).le,hzL i⟩
  have hrSmall(i:Option (Fin p)):r₀ i<Lsmall.k i:=by cases i with|none=>exact Lsmall.pos _|some i=>exact hzS i
  have hCompact:∀C₀:Set ℂ,IsCompact C₀→C₀⊆physicalDomain U K→∀i,C₀ᶜ∈physicalF U K i:=
    fun _ hC hSub=>actual_compact_avoids_ends hC hSub
  obtain ⟨E,hE,hEi⟩:=actual_low_trim_homeomorph H L C.openDomain hCompact r₀ hr₀
  have hPhase(i:ZMod p):(Tm k).K i=K (phase i)∧(Tm k).B i=(Tm k).K i∪P (some (phase i)) '' S (z (phase i))∧
      frontier ((Tm k).B i)=(fun x:ℝ=>P (some (phase i)) ((x:ℂ)+(z (phase i):ℂ)*I)) '' Icc 0 1:=
    ⟨(hTm k i).1,(hTm k i).2.2.1,by simpa [z] using (hTm k i).2.2.2⟩
  have hV:trimmed H L r₀=U\⋃i:ZMod p,closure ((Tm k).B i):=actual_trimmed_target_eq H L (Tm k) z (fun i=>⟨hz i,hzL i⟩) hPhase
  have hFr(i:ZMod p):frontier ((Tm k).B i)=(fun x:ℝ=>P (some (phase i)) ((x:ℂ)+(r₀ (some (phase i)):ℂ)*I)) '' Icc 0 1:=(hPhase i).2.2
  have hVreg:trimmed H L r₀⊆(criticalValueSet d c N₀)ᶜ:=by rw [hV];exact actual_thin_target_regular (τ:=τ) (Om k)
  have hCloseOld(i:ZMod p):closure ((Tm k).B i)⊆(Tm 0).B i:=by
    have hk':k-1+1=k:=by omega
    rw [←hk']
    exact (R.refine_closed (k-1) i).trans (B_antitone R i (Nat.zero_le _))
  have hLowOld(i:ZMod p):P (some (phase i)) '' S (L.k (some (phase i)))⊆(Tm 0).B i:=by
    have hB0:(Tm 0).B i=(Tm 0).K i∪P (some (phase i)) '' S (y (phase i)):=by simpa using (hTm 0 i).2.2.1
    rw [hB0]
    exact (image_mono (S_mono (hL _).le)).trans subset_union_right
  obtain ⟨q₀,e₀,⟨Cs⟩,hUbS,hUsS,hCS,hFS,hNS⟩:=actual_thin_source_physical_holes (τ:=τ) (Om k) hd hc hp hU
    (fun i=>(hTm k i).2.1) (hCdis k) (hCsub k)
  obtain ⟨Ps,hs,Hs,hConnS,Es,_,_⟩:=actual_physical_end_system Cs hUbS hUsS hCS hFS hNS
  obtain ⟨Ls,⟨Buf⟩,hXY⟩:=actual_primary_buffer_provider (τ:=τ) (O:=Om k) (hd:=hd) (K:=K) (e:=e₀) (Hₛ:=Hs) (Ex:=Es)
    (O':=Om 0) (Cₛ:=Cs) (hO:=hU) (hK:=fun i=>(hTm k i).1) (hOeq:=rfl) (hOldK:=R.cores k) (hOldB:=hCloseOld)
  let co:ZMod p→ℝ→ℂ:=fun i x=>P (some (phase i)) ((x:ℂ)+(r₀ (some (phase i)):ℂ)*I)
  have hCod(i:ZMod p)(x:ℝ):DifferentiableAt ℝ (co i) x:=by
    let q:ℝ→ℂ:=fun x=>(x:ℂ)+(r₀ (some (phase i)):ℂ)*I
    have hq:DifferentiableAt ℝ q x:=by unfold q;fun_prop
    have hHeight:r₀ (some (phase i))<h (some (phase i)):=(hzL _).trans ((half_lt_self (L.pos _)).trans_le ((L.half _).trans (half_le_self (H.pos _).le)))
    have hMem:q x∈S (h (some (phase i))):=by
      have hIm:(q x).im=r₀ (some (phase i)):=by simp [q]
      change 0<(q x).im∧(q x).im<h (some (phase i))
      rw [hIm]
      exact ⟨hz _,hHeight⟩
    exact (((H.af _).diff.differentiableAt ((isOpen_S _).mem_nhds hMem)).restrictScalars ℝ).comp x hq
  have hCom(i:ZMod p)(x:ℝ):co i x∈frontier ((Tm k).B i):=by
    rw [hFr]
    let j:ℤ:=⌊x⌋
    have hj:x-(j:ℝ)∈Icc (0:ℝ) 1:=⟨sub_nonneg.2 (Int.floor_le _),(Int.fract_lt_one _).le⟩
    refine ⟨x-(j:ℝ),hj,?_⟩
    let u:ℂ:=((x-(j:ℝ):ℝ):ℂ)+(r₀ (some (phase i)):ℂ)*I
    have hS:u∈S (h (some (phase i))):=by
      have hu:u.im=r₀ (some (phase i)):=by simp [u]
      change 0<u.im∧u.im<h (some (phase i))
      rw [hu]
      exact ⟨hz _,(hzL _).trans ((half_lt_self (L.pos _)).trans_le ((L.half _).trans (half_le_self (H.pos _).le)))⟩
    have he:((x-(j:ℝ):ℝ):ℂ)+(r₀ (some (phase i)):ℂ)*I+(j:ℂ)=(x:ℂ)+(r₀ (some (phase i)):ℂ)*I:=by push_cast;ring
    change P (some (phase i)) u=P (some (phase i)) ((x:ℂ)+(r₀ (some (phase i)):ℂ)*I)
    exact ((H.af _).per hS j).symm.trans (congrArg (P (some (phase i))) he)
  obtain ⟨nQ,Q,hQd,hQsrc,hQout⟩:=actual_source_frontiers_finite_contours (τ:=τ) (Om k) hd hc hU
    (hCdis k) co hCod hCom (fun i=>(hFr i).symm)
  obtain ⟨W⟩:=actual_measured_walk_data (τ:=τ) (O:=Om k) (hd:=hd) (H:=H) (L:=L) (C:=C) (D:=D) (e:=e₀) (Hₛ:=Hs) (Ex:=Es) (Lₛ:=Ls)
    (hc:=hc) (hO:=hU) (hJ:=fun i=>(hTm k i).2.1) (hClosed:=hCdis k) (hSub:=hCsub k) (hK:=fun i=>(hTm k i).1)
    (hKconn:=hConn) (hKfull:=hFull) (hKnon:=hNon) (Q:=Q) (hQd:=hQd) (hQsrc:=hQsrc) (hQout:=hQout) Buf hXY
  have he:physicalDomain (F₀ ⁻¹' U) (fun i:Fin q₀=>closure (e₀ i).val)=physicalSource (d:=d) (c:=c) (n:=N₀) (trimmed H L r₀):=by
    calc
      _ = F₀ ⁻¹' (U\⋃i:ZMod p,closure ((Tm k).B i)):=actual_thin_source_preimage (τ:=τ) (Om k) hd e₀
      _ = _:=congrArg (fun X:Set ℂ=>F₀ ⁻¹' X) hV.symm
  let Pr:=literalProj hd H L r₀ (E:=E) e₀ Hs Ls he A b hneq C.openDomain
  have hMarks:=actual_literal_projection_marks hd H L Ex r₀ hr₀ hz hEi hV hFr e₀ Hs Ls he A b hneq C.openDomain hB hB1
  have hCard:=actual_literal_projection_card hd H L Ex r₀ hr₀ hz hEi hV hFr e₀ Hs Ls he A b hneq C.openDomain
    hCloseOld (fun i=>by rw [(hTm k i).1];exact hNon _) hVreg (fun C' hC' i=>hCompact _ (hC'.image continuous_subtype_val) (by rintro _ ⟨x,_,rfl⟩;exact x.property) i) hLowOld hE
  have hSelMetric:=actual_measured_selected_metric (τ:=τ) (O₀:=Om k) (hd:=hd) (C:=C) (H:=H) (L:=L) (Ex:=Ex)
    (r₀:=r₀) (hr₀:=hr₀) (hrPos:=hz) (E:=E) (hE:=hE) (hEi:=hEi) (hV:=hV) (hFr:=hFr) (e₀:=e₀)
    (Hs:=Hs) (Ls:=Ls) (Es:=Es) (he:=he) (A:=A) (b:=b) (hneq:=hneq) (hY:=C.openDomain) (hWt:=hWt)
    (hB1:=hB1) (hCompact:=hCompact) (η:=η) (hη1:=hη1) (hηCost:=hηCost) (hηr:=hzη) (D:=D) (W:=W) (DM:=DM)
    (O:=O) (hO:=fun Y=>(hO Y).1) (ε:=ε) (hSeeds:=hSeeds) (hRef:=hRef)
  have hEndMetric:=actual_measured_end_metric (τ:=τ) (O₀:=Om k) (hd:=hd) (C:=C) (H:=H) (L:=L) (Lsmall:=Lsmall) (Ex:=Ex)
    (r₀:=r₀) (hr₀:=hr₀) (hrSmall:=hrSmall) (hrZero:=rfl) (hrPos:=hz) (E:=E) (hEi:=hEi) (hFr:=hFr)
    (e₀:=e₀) (Hs:=Hs) (Ls:=Ls) (Es:=Es) (he:=he) (A:=A) (b:=b) (hneq:=hneq) (hY:=C.openDomain)
    (hB:=hB) (hVreg:=hVreg) (hCompact:=hCompact) (D:=D) (W:=W) (DM:=DM) (O:=O) (hO:=fun Y=>(hO Y).1)
    (l:=l) (r:=r) (ε:=ε) (δ:=δ) (hδ:=hδ) (hδH:=hδH) (hδE:=hδE) (hJ:=hJ) (hFar:=hFar) (hMiddle:=hMid)
    (hSeeds:=hSeeds) (hRef:=hRef)
  letI:MeasurableSpace W.Leaf:=W.mLeaf
  letI:IsFiniteMeasure W.μ:=W.finμ
  have hMass':A.horiz-1≤W.μ.real univ:=by rw [hMass,←W.mass];linarith
  let G:=actual_walk_leaf_geometry hd A Hs Ls Es e₀ W.μ W.noatom W.start W.g W.W Pr
    (fun s α hSel=>(hMarks s α hSel).1) (fun s α hSel=>(hMarks s α hSel).2) hCard W.smooth W.flow W.pos W.vel hEndMetric
  let B:=actual_full_base (Om k) hd A hD G
  refine ⟨B,rfl,⟨⟨?_,hMass',?_,?_⟩⟩⟩
  · intro i
    change w/((d:ℝ)*1)≤A.lw i
    simpa using hWidth i
  · intro ℓ Y hY
    obtain ⟨i,hi⟩:=actual_terminal Hs Ls Es e₀ (primaryIndex (τ:=τ) hd e₀ W.start) W.g W.W ℓ Y hY
    exact ⟨i,hi.symm⟩
  · intro s α hSel
    obtain ⟨ρ,hρ,hArea,hTest⟩:=hSelMetric s α hSel
    refine ⟨ρ,hρ,(lintegral_mono' Measure.restrict_le_self le_rfl).trans hArea,?_⟩
    intro ℓ j hj hEq
    exact actual_normalized_walk_len (hd:=hd) (e:=e₀) (μ:=W.μ) (start:=W.start) (g:=W.g) (W:=W.W) (hSmooth:=W.smooth)
      (F:=W.flow) (hFpos:=W.pos) (hFvel:=W.vel) ℓ ⟨j,hj⟩ ρ hρ (hTest ℓ ⟨j,hj⟩ hEq)
end GeneralMultibrot.ActualPrimitiveBaseSetup
