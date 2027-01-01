/- Actual finite proper source class counting at one thin inverse disk.
The target low end collar lies inside its genuine strictly enlarged
marked phase, and every source path approaches its actual old closed
disk. The enlargement preserves actual polynomial degree. Therefore
the class count is bounded by the ORIGINAL disk degree, independent
of the ambient iterate degree. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoRefinement
public import GeneralMultibrot.ActualPrimitivePseudoProperLiftClasses
@[expose] public section
noncomputable section
open Set Filter Topology Function Metric
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
open GeneralMultibrot.ActualPrimitivePseudoDiskFibers GeneralMultibrot.ActualPrimitivePseudoRegularCover
open GeneralMultibrot.ActualPrimitivePseudoRefinement GeneralMultibrot.ActualPrimitivePseudoProperLiftClasses
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualPrimitivePseudoThinLiftCount
set_option maxHeartbeats 3000000

variable {d p n:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M M':PseudoMarked d p c φ}
local notation "F"=>(criticalIter d c∘φ)

/-- The whole physical old source closure sits in the enlarged actual
component carrying the same physical center point. -/
theorem actual_pseudo_refinement_closed_component (hd:2≤d)
    (hSub:∀i,closure (M.B i)⊆M'.B i)(i:ZMod p){x:ℂ}(hx:x∈M.pre n i):
    closure (connectedComponentIn (M.pre n i) x)⊆connectedComponentIn (M'.pre n i) x:=by
  let U:=connectedComponentIn (M.pre n i) x
  have hMap:MapsTo (F^[n]) U (M.B i):=connectedComponentIn_subset _ _
  have hF:Continuous (F^[n]):=(iterate_proper (c:=c) (φ:=φ) hd n).continuous
  have hPre:closure U⊆M'.pre n i:=fun z hz=>hSub i ((hMap.closure hF) hz)
  exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn hx)) hPre

/-- True thin-path class count, preserving the exact local degree
of the OLD source disk under arbitrary genuine collar enlargement.
The hypotheses are only physical tail and actual proper-class facts,
not any cardinal/multiplicity estimate. -/
theorem actual_pseudo_thin_class_count {ι Λ:Type}(hd:2≤d)
    {β₀:NoWanderingDomains.BeltramiCoeff}(hQC:NoWanderingDomains.IsQCAnalytic φ β₀)
    (hSub:∀i,closure (M.B i)⊆M'.B i)
    (V:Set ℂ)(hV:V⊆(actualPseudoValues F n)ᶜ)
    (i:ZMod p)(x:ℂ)(hx:x∈M.pre n i)
    {y:ℂ}(hy:y∈M.B i)(hReg:y∉actualPseudoValues F n)
    (O:ι→Set V)(hO:∀j,IsOpen (O j))(hSep:Pairwise (Disjoint on O))
    (K:Set V)(hK:IsCompact K)(hCover:Kᶜ⊆⋃j,O j)(e:ι)
    (hE:∀z∈O e,(z:ℂ)∈M'.B i)
    (α:J→V)(hα:Continuous α)
    (β:Λ→J→pseudoSource (d:=d) (c:=c) (φ:=φ) (n:=n) V)(hβ:∀j,Continuous (β j))
    (hProj:∀j,PHom (pseudoProjection (d:=d) (c:=c) (φ:=φ) (n:=n) V∘β j) α)
    (hPhys:∀j:Λ,∀U:Set ℂ,IsOpen U→closure (connectedComponentIn (M.pre n i) x)⊆U→
      ∃r>0,∀t:J,(t:ℝ)<r→(β j t:ℂ)∈U)
    (hStart:∀j:Λ,∃r>0,∀t:J,(t:ℝ)<r→ pseudoProjection (d:=d) (c:=c) (φ:=φ) (n:=n) V (β j t)∈O e)
    (hαlow:∃r>0,∀t:J,(t:ℝ)<r→ α t∈O e)
    (hDistinct:Pairwise fun j k=>¬∃γ:J→pseudoSource (d:=d) (c:=c) (φ:=φ) (n:=n) V,PHom (β j) γ∧PHom (β k) γ):
    Finite Λ∧Nat.card Λ≤(M.actualTower hd).deg d n ⟨_,⟨i,x,hx,rfl⟩⟩:=by
  have hBsub(i:ZMod p):M.B i⊆M'.B i:=subset_closure.trans (hSub i)
  have hx':x∈M'.pre n i:=hBsub i hx
  let U:=connectedComponentIn (M'.pre n i) x
  have hUo:IsOpen U:=(M'.pre_open hd n i).connectedComponentIn
  have hUincl:closure (connectedComponentIn (M.pre n i) x)⊆U:=actual_pseudo_refinement_closed_component hd hSub i hx
  have hBoth(j:Λ):∃r>0,∀t:J,(t:ℝ)<r→(β j t:ℂ)∈U∧
      pseudoProjection (d:=d) (c:=c) (φ:=φ) (n:=n) V (β j t)∈O e:=by
    obtain ⟨r,hr,hR⟩:=hPhys j U hUo hUincl
    obtain ⟨s,hs,hS⟩:=hStart j
    exact ⟨min r s,lt_min hr hs,fun t ht=>⟨hR _ (ht.trans_le (min_le_left _ _)),hS _ (ht.trans_le (min_le_right _ _))⟩⟩
  have hαL:∃r>0,∀t:J,(t:ℝ)<r→(α t:ℂ)∈M'.B i:=by
    obtain ⟨r,hr,hR⟩:=hαlow;exact ⟨r,hr,fun t ht=>hE _ (hR t ht)⟩
  obtain ⟨hFin,hCard⟩:=actual_pseudo_degree_bounds_proper_arc_classes (M:=M') hd hQC V hV i x hx' O hO hSep K hK hCover e hE
    α hα β hβ hProj hBoth hαL hDistinct
  exact ⟨hFin,hCard.trans_eq (actual_pseudo_refinement_degree hd hBsub n i hx hy hReg).symm⟩

end GeneralMultibrot.ActualPrimitivePseudoThinLiftCount
