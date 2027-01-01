/- Construct the complete actual refined inverse-island palette
in the selected old outer cap, locate the TWO true specified
thin inverse components, and derive both genuine global
peripheral budgets. The full deeper target family may have
members in other old periodic bushes; do not assume all lie
in the selected old cap. -/
module
public import GeneralMultibrot.ActualDLSelectedGlobalRefinedIslandFamily
public import GeneralMultibrot.ActualDLPrescribedThinIslandIndex
public import GeneralMultibrot.ActualDLPeriodicTrueStepThree
@[expose] public section
noncomputable section
open Set Function Topology Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualDLSewnFineIslandFamily
open GeneralMultibrot.ActualDLPrescribedThinIslandIndex GeneralMultibrot.ActualDLPeriodicTrueStepThree
open GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualPeriodicPhysicalFullTower
namespace GeneralMultibrot.ActualDLActualThinStepThreePair
set_option maxHeartbeats 2800000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_two_thin_step_three_budgets {d t e p q:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    (B:Fin p→Set ℂ)(B':Fin q→Set ℂ)(b':Fin q→ℂ)
    (hB:∀i,IsCompact (B i))(hBc:∀i,IsConnected (B i))(hBf:∀i,IsPreconnected (B i)ᶜ)
    (hBn:∀i,(B i).Nontrivial)(hBd:Pairwise fun i j=>Disjoint (B i) (B j))
    (hB':∀i,IsCompact (B' i))(hB'c:∀i,IsConnected (B' i))(hB'f:∀i,IsPreconnected (B' i)ᶜ)
    (hB'n:∀i,(B' i).Nontrivial)(hB'd:Pairwise fun i j=>Disjoint (B' i) (B' j))(hb':∀i,b' i∈B' i)
    (idx:Fin q→Fin p)(hNested:∀j,B' j⊆B (idx j))(hMeet:∀i,(B i∩⋃j,B' j).Nonempty)
    {H:ℝ}(hH:0<H)(hBV:∀i,B i⊆{z:ℂ|greenPotential d c z<H})
    (hCV:criticalValueSet d c t⊆⋃j,B' j)
    {K:Set ℂ}{i:Fin p}{x:ℂ}
    (hx:((criticalIter d c)^[t]) x∈B i)
    (hK:K=connectedComponentIn (((criticalIter d c)^[t])⁻¹'B i) x)
    (A:FilledEnd (((criticalIter d c)^[t])⁻¹'({z:ℂ|greenPotential d c z<H}\⋃j,B j)) K)
    (D:FilledEnd ({z:ℂ|greenPotential d c z<H}\⋃j,B j) (B i))
    (R:MarkedReturn A D ((criticalIter d c)^[t]) e)
    (E:Fin 2→Set ℂ)(j:Fin 2→Fin q)
    (hEn:∀v,(E v).Nonempty)(hEK:∀v,E v⊆K)(hEd:Disjoint (E 0) (E 1))
    (hE:∀v,∀z∈E v,E v=connectedComponentIn (((criticalIter d c)^[t])⁻¹'B' (j v)) z)
    (D':∀j:Fin q,FilledEnd ({z:ℂ|greenPotential d c z<H}\⋃l,B' l) (B' j))
    {M:ℝ}(hM:∀j,(D' j).h⁻¹≤M):
    ∃κ:Type,∃hκ:Fintype κ,∃J:κ→Set ℂ,∃k:κ→Fin q,∃thin:Fin 2→κ,
      (∀v,IsCompact (J v)∧IsConnected (J v)∧IsPreconnected (J v)ᶜ∧(J v).Nontrivial)∧
      Pairwise (fun v w=>Disjoint (J v) (J w))∧
      (⋃v,J v)=K∩((criticalIter d c)^[t])⁻¹'(⋃l,B' l)∧
      thin 0≠thin 1∧(∀v,J (thin v)=E v∧k (thin v)=j v)∧
      ∀v:Fin 2,width volume (actualOtherIslandFamily A.D (fun l=>A.H ''J l) (thin v))≤ENNReal.ofReal ((e:ℝ)*M):=by
  classical
  have hNest:(⋃j,B' j)⊆⋃j,B j:=iUnion_subset fun j=>(hNested j).trans (subset_iUnion B _)
  have hLocal:∀j,(B' j∩B i).Nonempty→B' j⊆B i:=by
    intro j hj
    obtain ⟨z,hz,hzi⟩:=hj
    have he:idx j=i:=by
      by_contra hn
      exact disjoint_left.1 (hBd hn) (hNested j hz) hzi
    exact he ▸ hNested j
  obtain ⟨κ,hκ,k,J,hJ,hJd,hAll⟩:=actual_selected_global_refined_island_family hd hK B' b'
    hB' hB'c hB'f hB'n hb' (fun j l h=>hB'd h) hLocal
  letI:Fintype κ:=hκ
  have hComp:∀v,∀z∈J v,J v=connectedComponentIn (((criticalIter d c)^[t])⁻¹'B' (k v)) z:=fun v=>(hJ v).2.2.2.2.2.2
  obtain ⟨thin,ht,hThin⟩:=actual_two_prescribed_thin_island_indices hB'd J k hAll hComp E j hEn hEK hE hEd
  refine ⟨κ,hκ,J,k,thin,fun v=>⟨(hJ v).2.1,(hJ v).2.2.1,(hJ v).2.2.2.1,(hJ v).2.2.2.2.1⟩,
    hJd,hAll,ht,hThin,?_⟩
  intro v
  exact actual_periodic_true_step_three hd hc B B' hB hBc hBf hBn hBd hB' hB'c hB'f hB'n hB'd hNest hMeet
    hH hBV hCV hx hK A D R J k (fun v=>(hJ v).2.1) (fun v=>(hJ v).2.2.1)
    (fun v=>(hJ v).2.2.2.1) (fun v=>(hJ v).2.2.2.2.1) hJd hAll hComp (fun v=>(hJ v).2.2.2.2.2.1)
    (thin v) (D' (k (thin v))) (hM _)

end GeneralMultibrot.ActualDLActualThinStepThreePair
