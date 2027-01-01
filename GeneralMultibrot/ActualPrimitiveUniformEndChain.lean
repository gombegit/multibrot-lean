/- Exact original and refined physical end models, same physical selected end metric for every test. Original unbuilt drafts SHA archived. -/
module
public import GeneralMultibrot.ActualPrimitiveOriginalEndDegree
public import GeneralMultibrot.ActualPrimitiveSourceEndIntegration
public import GeneralMultibrot.ActualPrimitiveOmittedGapChain
public import GeneralMultibrot.ActualPrimitiveMarkedRefinement
public import GeneralMultibrot.ActualPrimitiveAllEndTests
@[expose] public section
/- Preserved original source: ActualPrimitiveOriginalEndModels.lean -/
section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover GeneralMultibrot.PrimitiveActualBaseMonodromy GeneralMultibrot.PrimitiveActualDiskFibers GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualPrimitiveOriginalCoreComponents GeneralMultibrot.ActualPrimitiveOriginalEndDegree
open GeneralMultibrot.ActualPrimitiveEndMetricPhysicalCoordinate GeneralMultibrot.ActualPrimitiveMarkedGapLength
open GeneralMultibrot.ActualPrimitiveSourceLowSeeds GeneralMultibrot.CanonicalPeriodicGapArea
open GeneralMultibrot.PrimitiveActualEndMetric
namespace GeneralMultibrot.ActualPrimitiveOriginalEndModels
set_option maxHeartbeats 3000000

/-- Exact local analytic cover connecting an original compact source
end to its literal target end. -/
structure EndModel (X K:Set ℂ)(Q F:ℂ→ℂ)(k:ℝ)(e:ℕ) where
  P:ℂ→ℂ
  h:ℝ
  af:AF X (𝓝ˢ K) P h
  onto:∀s>0,∃O∈𝓝ˢ K,O∩X⊆P '' S (min s h)
  T:ℂ→ℂ
  R:ℂ→ℂ
  pos:0<e
  Td:DifferentiableOn ℂ T (S h)
  Rd:DifferentiableOn ℂ R (S k)
  Tm:MapsTo T (S h) (S k)
  Rm:MapsTo R (S k) (S h)
  RT:∀z∈S h,R (T z)=z
  TR:∀z∈S k,T (R z)=z
  deck:∀z∈S h,T (z+1)=T z+(e:ℂ)
  maps:∀z∈S h,Q (T z)=F (P z)
  low:∀ε>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<ε

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{M:ℕ→Marked d p c}
local notation "n"=>τ*p
local notation "F"=>(criticalIter d c)^[n]

theorem actual_original_end_model (R:RefiningMarks M)(hd:2≤d)
    (Y:(M 0).level n){V:Set ℂ}(hV:IsOpen V)(hReg:V⊆(PolynomialCovering.criticalValueSet d c n)ᶜ)
    {P Q θ:ℂ→ℂ}{h k:ℝ}
    (A:AF (F ⁻¹' V) (𝓝ˢ (originalCore Y)) P h)
    (B:UniversalEnd V (𝓝ˢ ((M 0).K (ov Y))) θ Q k)
    (Aonto:∀s>0,∃O∈𝓝ˢ (originalCore Y),O∩(F ⁻¹' V)⊆P '' S (min s h)):
    Nonempty (EndModel (F ⁻¹' V) (originalCore Y) Q F k (((M 0).actualTower hd).deg d n Y)):=by
  obtain ⟨T,G,e,he,hD,Td,Gd,Tm,Gm,hT,hG,hRT,hTR,hDeck,hLo,hGlo⟩:=
    actual_original_peripheral_degree R hd Y hV hReg A B Aonto
  have hE:((e.toNat:ℕ):ℤ)=e:=Int.toNat_of_nonneg he.le
  rw [←hD]
  refine ⟨⟨P,h,A,Aonto,T,G,(by omega),Td,Gd,Tm,Gm,hRT,hTR,?_,hT,hLo⟩⟩
  intro z hz
  rw [hDeck z hz]
  congr 1
  exact_mod_cast hE.symm

namespace EndModel
variable {X K:Set ℂ}{Q f:ℂ→ℂ}{k:ℝ}{e:ℕ}(E:EndModel X K Q f k e)

/-- This one true original-source metric serves any oriented end
test in the exact common selected-interval complement. -/
theorem actual_density (hX:IsOpen X)(hk:0<k)
    {C:Set ℝ}(hPer:∀x:ℝ,∀j:ℤ,infDist (x+(1/k)*(j:ℝ)) C≤1↔infDist x C≤1)
    {L ε:ℝ}(hL:0≤L)(hε:0≤ε)(hε8:ε≤1/8)(hSmall:8*ε*(L+1)≤1)
    (hEnergy:(∫⁻w,(density (1/k) {x|infDist x C≤1} w)^2)≤ENNReal.ofReal L):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻w,ρ w^2)≤ENNReal.ofReal ((e:ℝ)*(L+1))∧
      TargetLiftMetricControl E.P E.R k ε C ρ:=
  actual_end_metric_for_target_lifts E.af hX hk E.pos E.Td E.Rd E.Tm E.Rm E.RT E.TR E.deck
    hPer hL hε hε8 hSmall hEnergy

/-- Every finite test has one common physical neighborhood of the
original compact source core, independent of the later choice
of sufficiently thin source contour. -/
theorem actual_all_low_seeds {ξ:Type}[Fintype ξ](ε:ξ→ℝ)(hε:∀i,0<ε i):
    ∃O:Set ℂ,IsOpen O∧K⊆O∧∀j,∀z∈O∩X,∃u∈S E.h,E.P u=z∧E.T u∈S (ε j):=
  actual_source_all_low_tests E.af E.onto E.Tm E.low ε hε

end EndModel
end GeneralMultibrot.ActualPrimitiveOriginalEndModels

end

/- Preserved original source: ActualPrimitiveRefinedEndModels.lean -/
section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover GeneralMultibrot.PrimitiveActualBaseMonodromy GeneralMultibrot.PrimitiveActualDiskFibers GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualPrimitiveOriginalCoreComponents GeneralMultibrot.ActualPrimitiveUniformCoreCutoff
open GeneralMultibrot.ActualPrimitiveMarkedRefinement GeneralMultibrot.ActualPrimitiveOriginalEndModels
namespace GeneralMultibrot.ActualPrimitiveRefinedEndModels
set_option maxHeartbeats 3000000

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{M:ℕ→Marked d p c}(R:RefiningMarks M)(hd:2≤d)
local notation "n"=>τ*p
local notation "F"=>(criticalIter d c)^[n]

/-- Exact degree of the actual refined disk determined by the same
original compact source core. -/
theorem actual_refined_end_degree (m:ℕ)(W:(M m).level n)(Y:(M 0).level n)
    (hY:ov Y=ov W)(hSame:∀x (hx:x∈originalCore Y),refinedDisk R Y x hx m=W):
    ((M m).actualTower hd).deg d n W=((M 0).actualTower hd).deg d n Y:=by
  obtain ⟨x,hx⟩:=((actual_original_inverse_core R hd Y).2.2.2.1).nonempty
  let i:=ov Y
  have hX0:x∈(M 0).pre n i:=(M 0).Ksub i hx.2
  have hXm:x∈(M m).pre n i:=core_mem R m i hx.2
  have hSub:∀j,(M m).B j⊆(M 0).B j:=fun j=>B_antitone R j (Nat.zero_le m)
  have hCV:(criticalValueSet d c n).Finite:=(Set.finite_Icc 1 n).image _
  obtain ⟨y,hy,hReg⟩:=((M 0).Kconn i).isPreconnected.infinite_of_nontrivial (R.core_nontriv i) |>.exists_notMem_finite hCV
  have hyM:y∈(M m).B i:=core_mem R m i hy
  have he:=actual_refinement_degree hd hSub n i hXm hyM hReg
  have hW:⟨connectedComponentIn ((M m).pre n i) x,⟨i,x,hXm,rfl⟩⟩=W:=hSame x hx
  have hYeq:(⟨connectedComponentIn ((M 0).pre n i) x,⟨i,x,hX0,rfl⟩⟩:(M 0).level n)=Y:=by
    obtain ⟨j,z,hz,hYZ⟩:=Y.property
    have hij:i=j:=(over_iff hd Y j).2 (by rw [hYZ];exact actual_marked_iterate_component_onto (M 0) hd n j z hz)
    apply Subtype.ext
    change connectedComponentIn ((M 0).pre n i) x=Y.val
    rw [hij,hYZ]
    exact (connectedComponentIn_eq (show x∈connectedComponentIn ((M 0).pre n j) z from hYZ ▸ hx.1)).symm
  rwa [hW,hYeq] at he

/-- The original disk whose compact core anchors a refined disk is
unique. Both original and new contours are literal true components. -/
theorem actual_refined_end_anchor (m:ℕ)(W:(M m).level n):
    ∃Y:(M 0).level n,ov Y=ov W∧
      (∀x (hx:x∈originalCore Y),refinedDisk R Y x hx m=W)∧
      ((M m).actualTower hd).deg d n W=((M 0).actualTower hd).deg d n Y:=by
  obtain ⟨Y,hY,hS⟩:=actual_refined_disk_has_old_core R hd m W
  exact ⟨Y,hY,hS,actual_refined_end_degree R hd m W Y hY hS⟩

include R in
/-- Uniform physical neighborhoods of original inverse compact
ends, then genuine shared sufficiently thin contour. The same
fine disk has the same exact local degree as its original core. -/
theorem actual_uniform_refined_end_with_degree [Fintype ((M 0).level n)]
    (O:(M 0).level n→Set ℂ)(hO:∀Y,IsOpen (O Y))(hKO:∀Y,originalCore Y⊆O Y):
    ∃m₀,∀m≥m₀,∀W:(M m).level n,∃Y:(M 0).level n,ov Y=ov W∧closure W.val⊆O Y∧
      ((M m).actualTower hd).deg d n W=((M 0).actualTower hd).deg d n Y:=by
  have hNon(Y:(M 0).level n):(originalCore Y).Nonempty:=(actual_original_inverse_core R hd Y).2.2.2.1.nonempty
  choose x hx using hNon
  choose m₀ hm₀ using fun Y:(M 0).level n=>actual_refined_disk_eventually_inside R hd Y (x Y) (hx Y) (hO Y) (hKO Y)
  let q:=∑Y,m₀ Y
  refine ⟨q,?_⟩
  intro m hm W
  obtain ⟨Y,hY,hS,hD⟩:=actual_refined_end_anchor R hd m W
  have hn:m₀ Y≤q:=Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ Y)
  exact ⟨Y,hY,(hS (x Y) (hx Y)) ▸ hm₀ Y m (hn.trans hm),hD⟩

end GeneralMultibrot.ActualPrimitiveRefinedEndModels

end

/- Preserved original source: ActualPrimitiveUniformEndChoices.lean -/
section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualEndMetric GeneralMultibrot.CanonicalPeriodicGapArea
open GeneralMultibrot.ActualPrimitiveOriginalEndModels GeneralMultibrot.ActualPrimitiveRefinedEndModels
open GeneralMultibrot.ActualPrimitiveOriginalCoreComponents GeneralMultibrot.ActualPrimitiveUniformCoreCutoff
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover GeneralMultibrot.PrimitiveActualBaseMonodromy GeneralMultibrot.PrimitiveActualDiskFibers GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.ActualPrimitiveAllEndTests GeneralMultibrot.ActualPrimitiveMarkedGapLength
namespace GeneralMultibrot.ActualPrimitiveUniformEndChoices
set_option maxHeartbeats 3200000

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{M:ℕ→Marked d p c}
local notation "n"=>τ*p
local notation "F"=>(criticalIter d c)^[n]

theorem actual_uniform_refined_end_choices (R:RefiningMarks M)(hd:2≤d)[Fintype ((M 0).level n)]
    {X:Set ℂ}(hX:IsOpen X)
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}(hh:∀i,0<h i)
    {κ w Wout Cerr:ℝ}(A:Arcs p κ w Wout Cerr)
    (E:∀Y:(M 0).level n,EndModel X (originalCore Y) (P (some (phase (ov Y)))) F (h (some (phase (ov Y)))) (((M 0).actualTower hd).deg d n Y))
    (Lk:Option (Fin p)→ℝ)(hLk:∀i,0<Lk i)
    (l r:∀j:EndTest A,j.val.2→ℝ)(ε:EndTest A→ℝ)
    (hTest:∀j,0<ε j∧ε j≤1/8∧0≤budget A j∧8*ε j*(budget A j+1)≤1)
    (hEner:∀j,let k:=h (e A j);let C:=(·/k) '' Cm (fun u=> -r j u) (fun u=> -l j u)
          (∀x:ℝ,∀v:ℤ,infDist (x+(1/k)*(v:ℝ)) C≤1↔infDist x C≤1)∧
          (∫⁻z,(density (1/k) {x|infDist x C≤1} z)^2)≤ENNReal.ofReal (budget A j)):
    ∃O:(M 0).level n→Set ℂ,(∀Y,IsOpen (O Y)∧originalCore Y⊆O Y)∧
      (∀Y j,∀z∈O Y∩X,∃u∈S (E Y).h,(E Y).P u=z∧
        (E Y).T u∈S (min (ε j*h (some (phase (ov Y)))) (Lk (some (phase (ov Y))))))∧
      ∃m₀,∀m≥m₀,∀W:(M m).level n,∃Y:(M 0).level n,
        ov Y=ov W∧closure W.val⊆O Y∧
        ((M m).actualTower hd).deg d n W=((M 0).actualTower hd).deg d n Y∧
        ∀j:EndTest A,j.val.1=ov W→
          ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧
          (∫⁻z,ρ z^2)≤ENNReal.ofReal (((M m).actualTower hd).deg d n W*(budget A j+1))∧
          TargetLiftMetricControl (E Y).P (E Y).R (h (some (phase (ov Y)))) (ε j)
            ((·/(h (some (phase (ov Y))))) '' Cm (fun u=> -r j u) (fun u=> -l j u)) ρ:=by
  classical
  let test(Y:(M 0).level n)(j:EndTest A):ℝ:=min (ε j*h (some (phase (ov Y)))) (Lk (some (phase (ov Y))))
  have hPos(Y:(M 0).level n)(j:EndTest A):0<test Y j:=lt_min (mul_pos (hTest j).1 (hh _)) (hLk _)
  choose O hOo hKO hSeeds using fun Y=>(E Y).actual_all_low_seeds (test Y) (hPos Y)
  refine ⟨O,fun Y=>⟨hOo Y,hKO Y⟩,hSeeds,?_⟩
  obtain ⟨m₀,hC⟩:=actual_uniform_refined_end_with_degree R hd O hOo hKO
  refine ⟨m₀,fun m hm W=>?_⟩
  obtain ⟨Y,hY,hW,hDeg⟩:=hC m hm W
  refine ⟨Y,hY,hW,hDeg,?_⟩
  intro j hj
  have hEq:e A j=some (phase (ov Y)):=by unfold e;rw [hj,←hY]
  have hP:=hEner j
  rw [hEq] at hP
  obtain ⟨ρ,hρ,hA,hLen⟩:=(E Y).actual_density hX (hh _) hP.1 (hTest j).2.2.1 (hTest j).1.le (hTest j).2.1 (hTest j).2.2.2 hP.2
  rw [hDeg]
  exact ⟨ρ,hρ,hA,hLen⟩

end GeneralMultibrot.ActualPrimitiveUniformEndChoices

end

/- Preserved original source: ActualPrimitiveOriginalEndModelAssembly.lean -/
section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover GeneralMultibrot.PrimitiveActualBaseMonodromy GeneralMultibrot.PrimitiveActualDiskFibers GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.PrimitiveActualCycleDiagram
open GeneralMultibrot.ActualPrimitiveOriginalCoreComponents GeneralMultibrot.ActualPrimitiveOriginalEndModels
namespace GeneralMultibrot.ActualPrimitiveOriginalEndModelAssembly
set_option maxHeartbeats 3600000

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{M:ℕ→Marked d p c}
local notation "n"=>τ*p
local notation "F"=>(criticalIter d c)^[n]

/-- Every physical inverse core receives the actual original
annular universal strip of the same punctured polynomial preimage.
Its projection is the already chosen target chart at its correct
physical phase, with exact local covering degree. -/
theorem actual_all_original_end_models (R:RefiningMarks M)(hd:2≤d)(hc:c∈multibrotSet d)(hp:2≤p)
    (O:Outer (M 0))(hO:O.U={z:ℂ|greenPotential d c z<1})
    (hJ:∀i,TauCeti.IsJordanDomain ((M 0).B i))
    (hClosed:Pairwise (Disjoint on fun i=>closure ((M 0).B i)))
    (hSub:∀i,closure ((M 0).B i)⊆O.U)
    {K:Fin p→Set ℂ}(hK:∀i:ZMod p,(M 0).K i=K (phase i))
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain O.U K) (physicalF O.U K) P h)
    (D:PhysicalHoles O.U K)
    {θ:Fin p→ℂ→ℂ}(A:∀i,UniversalEnd (physicalDomain O.U K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i))):
    ∀Y:(M 0).level n,
      Nonempty (EndModel (F ⁻¹' physicalDomain O.U K) (originalCore Y) (P (some (phase (ov Y)))) F (h (some (phase (ov Y)))) (((M 0).actualTower hd).deg d n Y)):=by
  let V:=physicalDomain O.U K
  have hKV:(⋃j:Fin p,K j)=⋃i:ZMod p,(M 0).K i:=by
    ext z;constructor
    · intro hz
      obtain ⟨j,hz⟩:=mem_iUnion.1 hz
      let i:=ZMod.finEquiv p j
      exact mem_iUnion.2 ⟨i,by rw [hK i];simpa [i,phase] using hz⟩
    · intro hz
      obtain ⟨i,hz⟩:=mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨phase i,(hK i) ▸ hz⟩
  have hReg:V⊆(criticalValueSet d c n)ᶜ:=by
    intro z hz hz'
    obtain ⟨m,hm,hmz⟩:=hz'
    have hMem:criticalOrbit d c m∈(M 0).K (m:ZMod p):=by simpa [criticalOrbit] using (M 0).core_iter m 0 (M 0).zero
    exact hz.2 (hKV.symm ▸ mem_iUnion.2 ⟨(m:ZMod p),hmz ▸ hMem⟩)
  obtain ⟨q,e,P₀,h₀,L,G,Ex,hProp,hEq⟩:=actual_original_source_end_system (τ:=τ) R O hd hc hp hO hJ hClosed hSub
  have hSrc:physicalDomain (F ⁻¹' O.U) (fun i:Fin q=>originalCore (e i))=F ⁻¹' V:=by rw [hEq,show V=O.U\⋃i:ZMod p,(M 0).K i from by unfold V physicalDomain;rw [hKV]]
  intro Y
  let j:=e.symm Y
  have he:e j=Y:=e.apply_symm_apply Y
  have B:AF (F ⁻¹' V) (𝓝ˢ (originalCore Y)) (P₀ (some j)) (h₀ (some j)):=by rw [←hSrc,←he];exact G.af (some j)
  have hOnt:∀s>0,∃W∈𝓝ˢ (originalCore Y),W∩(F ⁻¹' V)⊆P₀ (some j) '' S (min s (h₀ (some j))):=by
    intro s hs
    obtain ⟨W,hWo,hW,hWsub⟩:=Ex.inner j (min s (h₀ (some j))) (lt_min hs (G.pos _))
    exact ⟨W,hWo.mem_nhdsSet.2 (he ▸ hW),fun z hz=>hWsub ⟨hz.1,hSrc.symm ▸ hz.2⟩⟩
  have A':UniversalEnd V (𝓝ˢ ((M 0).K (ov Y))) (θ (phase (ov Y))) (P (some (phase (ov Y)))) (h (some (phase (ov Y)))):=by
    rw [hK]
    exact A _
  exact actual_original_end_model R hd Y D.openDomain hReg B A' hOnt

end GeneralMultibrot.ActualPrimitiveOriginalEndModelAssembly

end
