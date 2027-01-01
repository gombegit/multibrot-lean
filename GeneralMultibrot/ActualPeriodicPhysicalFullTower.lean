/-
Private all-degree Multibrot AL1.1. Simultaneously construct the genuine
physical marked filled charts at EVERY arbitrary inverse depth of the
actual finite periodic flower cycle. Boundedness and connectedness of
all full preimage domains are consequences of the actual forward
postcritical cycle. Independently chosen proper marked returns are
unique under composition from the genuine local immersion and compact
cap anchor. No artificial absolute-period degree or regular point input.
-/
module
public import GeneralMultibrot.ActualPeriodicPhysicalEndTower
public import GeneralMultibrot.ActualReturnDegree
public import GeneralMultibrot.ActualFilledReturnCommutation

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualFilledReturnCommutation
open GeneralMultibrot.ActualPeriodicPhysicalEndTower GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.ActualReturnDegree
noncomputable section
namespace GeneralMultibrot.ActualPeriodicPhysicalFullTower
set_option maxHeartbeats 2000000

def depthDomain {p:ℕ}(d:ℕ)(c:ℂ)(B:Fin p→Set ℂ)(V:Set ℂ)(k:ℕ):Set ℂ:=
  ((criticalIter d c)^[k]) ⁻¹'(V\⋃j,B j)

def depthFlower {p:ℕ}(d:ℕ)(c:ℂ)(σ:Fin p≃Fin p)(B:Fin p→Set ℂ)(b:Fin p→ℂ)(k:ℕ)(i:Fin p):Set ℂ:=
  connectedComponentIn (((criticalIter d c)^[k]) ⁻¹'B (((σ:Fin p→Fin p)^[k]) i)) (b i)

/-- All full preimage domains of the actual base open bounded domain
are bounded and connected. The forward periodic compact cycle
contains the true critical value and all its subsequent images. -/
theorem actual_periodic_full_preimage_domains {d:ℕ}(hd:2≤d)(c:ℂ){p:ℕ}
    (σ:Fin p≃Fin p)(B:Fin p→Set ℂ)(hF:∀i,MapsTo (criticalIter d c) (B i) (B (σ i)))
    {i₀:Fin p}(hc:c∈B i₀){V:Set ℂ}(hBV:∀i,B i⊆V)
    (hV:IsOpen V)(hVb:IsBounded V)(hVc:IsPreconnected V):
    ∀ k:ℕ,IsBounded (((criticalIter d c)^[k]) ⁻¹'V)∧IsPreconnected (((criticalIter d c)^[k]) ⁻¹'V):=by
  let F:=criticalIter d c
  have hC(k:ℕ):c∈(F^[k]) ⁻¹'V:=hBV _ (actual_cycle_iterate_maps σ B hF k i₀ hc)
  have hPre(k:ℕ):IsPreconnected ((F^[k]) ⁻¹'V):=by
    induction k with
    | zero=>simpa using hVc
    | succ k ih=>
      have hOpen:IsOpen ((F^[k]) ⁻¹'V):=hV.preimage (return_continuous d c k)
      have hh:=critical_preimage_connected hd c hOpen ih (hC k)
      rw [iterate_succ]
      exact hh
  exact fun k=>⟨iterate_preimage_bounded hd c k hVb,hPre k⟩

/-- A genuine marked proper filled return retaining its physical
projection, true compact cap and exact regular peripheral count. -/
structure MarkedReturn {Y Y' K K':Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' K')
    (F:ℂ→ℂ)(e:ℕ) where
  G:ℂ→ℂ
  maps:MapsTo G A.D B.D
  diff:DifferentiableOn ℂ G A.D
  proper:IsProperMap maps.restrict
  cap:MapsTo G A.C B.C
  ann:MapsTo G (A.D\A.C) (B.D\B.C)
  rel:∀z∈A.D,B.Q (G z)=F (A.Q z)
  count:∀z∈B.D\B.C,{v:ℂ|v∈A.D∧G v=z}.ncard=e

/-- Actual ALL-depth chosen filled chart family and genuine marked
proper full-cycle returns of exact d^s degree. No independent
connectedness assumption at each later depth, regular-point choice,
or absolute-period counting factor remains. -/
theorem actual_all_periodic_filled_depths {d:ℕ}(hd:2≤d)(c:ℂ){p:ℕ}
    (σ:Fin p≃Fin p)(B:Fin p→Set ℂ)(b:Fin p→ℂ)(hb:∀i,b i∈B i)
    (hBc:∀i,IsCompact (B i))(hBconn:∀i,IsConnected (B i))(hBf:∀i,IsPreconnected (B i)ᶜ)
    (hBn:∀i,(B i).Nontrivial)(hBd:∀i j,i≠j→Disjoint (B i) (B j))
    (hF:∀i,MapsTo (criticalIter d c) (B i) (B (σ i)))
    {i₀:Fin p}(hc:c∈B i₀)(hCycle:∀i j:Fin p,∃!r:Fin p,((σ:Fin p→Fin p)^[r.val]) i=j)
    {V:Set ℂ}(hBV:∀i,B i⊆V)(hV:IsOpen V)(hVb:IsBounded V)(hVc:IsPreconnected V):
    ∃ A:(k:ℕ)→(i:Fin p)→FilledEnd (depthDomain d c B V k) (depthFlower d c σ B b k i),
      ∀k s i,Nonempty (MarkedReturn (A (k+s*p) i) (A k i) ((criticalIter d c)^[s*p]) (d^s)):=by
  classical
  have hDomains:=actual_periodic_full_preimage_domains hd c σ B hF hc hBV hV hVb hVc
  have hA(k:ℕ)(i:Fin p):Nonempty (FilledEnd (depthDomain d c B V k) (depthFlower d c σ B b k i)):=
    actual_periodic_depth_filled_end hd c σ B b hb hBc hBconn hBf hBn hBd hF hV hBV k
      (hDomains k).1 (hDomains k).2 i
  let A:(k:ℕ)→(i:Fin p)→FilledEnd (depthDomain d c B V k) (depthFlower d c σ B b k i):=
    fun k i=>Classical.choice (hA k i)
  refine ⟨A,?_⟩
  intro k s i
  obtain ⟨e,he,heD,G,GM,Gd,hProp,hCap,hAnn,hRel,hCount⟩:=
    actual_periodic_filled_tower_return_all hd c σ B b hb hBc hBconn hBf hBn hBd hF hc hCycle hV k s i (A (k+s*p) i) (A k i)
  exact ⟨⟨G,GM,Gd,hProp,hCap,hAnn,hRel,hCount⟩⟩

/-- Chosen proper marked maps commute exactly under composition, from
actual physical projection and their genuine shared compact cap. -/
theorem actual_marked_return_composition_eq {Y₁ Y₂ Y₃ K₁ K₂ K₃:Set ℂ}
    (A:FilledEnd Y₁ K₁)(B:FilledEnd Y₂ K₂)(C:FilledEnd Y₃ K₃)
    {F:ℂ→ℂ}{n m e₁ e₂ e₃:ℕ}
    (R:MarkedReturn A B (F^[n]) e₁)(S:MarkedReturn B C (F^[m]) e₂)
    (T:MarkedReturn A C (F^[n+m]) e₃)(hAC:A.C.Nonempty):
    EqOn (S.G∘R.G) T.G A.D:=by
  obtain ⟨z,hz⟩:=hAC
  refine actual_filled_marked_compositions_equal C A.Dsimply.isPathConnected.isConnected.isPreconnected
    (S.diff.continuousOn.comp R.diff.continuousOn R.maps) T.diff.continuousOn (S.maps.comp R.maps) ?_
    (A.CD hz) (S.cap (R.cap hz)) (T.cap hz)
  intro w hw
  change C.Q (S.G (R.G w))=C.Q (T.G w)
  rw [S.rel _ (R.maps hw),R.rel _ hw,T.rel _ hw,Nat.add_comm n m,iterate_add_apply]

end GeneralMultibrot.ActualPeriodicPhysicalFullTower
