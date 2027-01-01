/- A genuine physical Phase A collar meets at most the one
corresponding critical orbit time in one full base return. Its actual
preimage component consequently has degree at most d, even at critical
target values. -/
module
public import GeneralMultibrot.ActualComponentVisitDegree
public import GeneralMultibrot.ActualPhaseABushMetricCollars
@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function Bornology
open scoped Classical
open GeneralMultibrot
open GeneralMultibrot.ActualKLFiberTelescope
open GeneralMultibrot.PrimitiveMarkedContacts
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualComponentVisitDegree

theorem visitCount_eq_zero_of_avoid {d n:ℕ}{c:ℂ}{V:Set ℂ}
    (h:∀ i : ℕ, 0 < i → i ≤ n → (criticalIter d c)^[i] 0∉V):visitCount d c V n=0:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [visitCount,ih (fun i hi hle=>h i hi (by omega)),if_neg (h (n+1) (by omega) le_rfl),zero_add]

theorem visitCount_le_one_of_unique {d n:ℕ}{c:ℂ}{V:Set ℂ}
    (h:∀ i j : ℕ, 0 < i → i ≤ n → 0 < j → j ≤ n →
      (criticalIter d c)^[i] 0∈V → (criticalIter d c)^[j] 0∈V → i=j):
    visitCount d c V n≤1:=by
  induction n with
  | zero=>simp [visitCount]
  | succ n ih=>
    rw [visitCount]
    by_cases hv:(criticalIter d c)^[n+1] 0∈V
    · have hPrev:visitCount d c V n=0:=by
        apply visitCount_eq_zero_of_avoid
        intro i hi hin hvi
        have he:=h i (n+1) hi (by omega) (by omega) le_rfl hvi hv
        omega
      rw [if_pos hv,hPrev,zero_add]
    · rw [if_neg hv,add_zero]
      exact ih (fun i j hi hin hj hjn hvi hvj=>h i j hi (by omega) hj (by omega) hvi hvj)

theorem actual_component_unique_visit_fiber_bound {d n:ℕ}(hd:2≤d)(c:ℂ){V:Set ℂ}
    (hVo:IsOpen V)(hVc:IsPreconnected V)(hVb:IsBounded V)(hVf:IsPreconnected Vᶜ)
    (h:∀ i j : ℕ, 0 < i → i ≤ n → 0 < j → j ≤ n →
      (criticalIter d c)^[i] 0∈V → (criticalIter d c)^[j] 0∈V → i=j)
    {a:ℂ}(ha:(criticalIter d c)^[n] a∈V):
    FiberBound ((criticalIter d c)^[n]) (connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) a) V d:=by
  intro w hw
  let T:={z:ℂ//z∈connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) a ∧
      (criticalIter d c)^[n] z=w}
  have hb:Nat.card T≤d:= (actual_component_degree_visit_bound hd c hVo hVc hVb hVf n ha w hw).trans
    (by have hc:=visitCount_le_one_of_unique h
        calc d^(visitCount d c V n)≤d^1:=pow_le_pow_right₀ (by omega) hc
          _=d:=pow_one d)
  letI:Finite T:=((actual_iterate_finite_fiber hd c n w).subset
    (show {z:ℂ|z∈connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) a∧(criticalIter d c)^[n] z=w}
      ⊆{z:ℂ|(criticalIter d c)^[n] z=w} from fun _ hz=>hz.2)).to_subtype
  letI:Fintype T:=Fintype.ofFinite _
  have hb':Fintype.card T≤d:=by rwa [←Nat.card_eq_fintype_card]
  let e:=Fintype.equivFin T
  exact ⟨e.toEmbedding.trans (Fin.castLEEmb hb')⟩

theorem actual_PhaseA_disjoint_collar_unique_visit {d p q:ℕ}{c:ℂ}
    (L:LittleReturn d c (p*q))(hq:0<q)(h0:(0:ℂ)∈littleFill L)
    {D:Fin p→Set ℂ}(hSub:∀i,actualFlower L i⊆D i)(hDis:Pairwise (Disjoint on D))
    (i:Fin p):
    ∀ j : ℕ, 0 < j → j ≤ p → (criticalIter d c)^[j] 0∈D i → j=i.val+1:=by
  intro j hj hjp hjD
  let k:Fin p:=⟨j-1,by omega⟩
  have hk:(criticalIter d c)^[j] 0∈actualFlower L k:=by
    apply mem_iUnion.mpr
    refine ⟨⟨0,hq⟩,0,h0,?_⟩
    simp only [Nat.zero_mul,Nat.zero_add,k]
    rw [show j-1+1=j by omega]
  have hkD:=hSub k hk
  have he:i=k:=by
    by_contra hne
    exact disjoint_left.1 (hDis hne) hjD hkD
  have hv:=congrArg Fin.val he
  change i.val=j-1 at hv
  omega

/-- The return degree holds on the genuine open preimage component
of each disjoint actual Phase A collar, without any guessed relation
between the old and newly selected round disks. -/
theorem actual_PhaseA_collar_return_fiber_bound {d p q:ℕ}(hd:2≤d){c:ℂ}
    (L:LittleReturn d c (p*q))(hq:0<q)(h0:(0:ℂ)∈littleFill L)
    {D:Fin p→Set ℂ}(hJ:∀i,TauCeti.IsJordanDomain (D i))
    (hSub:∀i,actualFlower L i⊆D i)(hDis:Pairwise (Disjoint on D))
    (i:Fin p){a:ℂ}(ha:(criticalIter d c)^[p] a∈D i):
    FiberBound ((criticalIter d c)^[p])
      (connectedComponentIn (((criticalIter d c)^[p])⁻¹' D i) a) (D i) d:=by
  have hFull:=ActualCircleEnergySeparation.actual_Jordan_compl_preconnected (hJ i)
  have hUnique:=actual_PhaseA_disjoint_collar_unique_visit L hq h0 hSub hDis i
  exact actual_component_unique_visit_fiber_bound hd c (hJ i).isOpen
    (hJ i).isConnected.isPreconnected (hJ i).isBounded hFull
    (fun j k hj hjp hk hkp hJd hKd=>(hUnique j hj hjp hJd).trans (hUnique k hk hkp hKd).symm) ha

end GeneralMultibrot.ActualComponentVisitDegree
