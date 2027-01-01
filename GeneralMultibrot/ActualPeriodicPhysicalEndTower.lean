/-
Private general-degree Multibrot AL1.1. Actual filled surface tower over
one chosen periodic component and its true nested physical inverse
components. Independently constructed actual filled charts at each
level admit genuine proper marked returns of exact degree d^s.
The lower level k is arbitrary. No global inverse for the physical
projection and no local connectivity of the compact holes are assumed.
-/
module
public import GeneralMultibrot.ActualPeriodicInverseDepthDegree
public import GeneralMultibrot.ActualPhysicalFilledEndFamily
public import GeneralMultibrot.ActualFilledCapDegree
public import GeneralMultibrot.ActualFilledInclusionConstruction

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualFineIslandComponentChain GeneralMultibrot.ActualPeriodicInverseDepthDegree
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPhysicalFilledEndFamily GeneralMultibrot.ActualFilledCapDegree
open GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualPeriodicPhysicalEndTower
set_option maxHeartbeats 2000000

/-- Every selected original periodic flower lies inside its actual
inflated compact inverse component. The whole exact fine obstacle
family yields the complete physical domain, so the genuine universal
annular filled chart at that component can be constructed. -/
theorem actual_periodic_depth_filled_end {d:ℕ}(hd:2≤d)(c:ℂ){p:ℕ}
    (σ:Fin p≃Fin p)(B:Fin p→Set ℂ)(b:Fin p→ℂ)(hb:∀i,b i∈B i)
    (hBc:∀i,IsCompact (B i))(hBconn:∀i,IsConnected (B i))(hBf:∀i,IsPreconnected (B i)ᶜ)
    (hBn:∀i,(B i).Nontrivial)(hBd:∀i j,i≠j→Disjoint (B i) (B j))
    (hF:∀i,MapsTo (criticalIter d c) (B i) (B (σ i)))
    {V:Set ℂ}(hV:IsOpen V)(hBV:∀i,B i⊆V)(k:ℕ)
    (hVb:IsBounded (((criticalIter d c)^[k]) ⁻¹'V))
    (hVc:IsPreconnected (((criticalIter d c)^[k]) ⁻¹'V))(i:Fin p):
    let F:=criticalIter d c
    let Y:=((F^[k]) ⁻¹'(V\⋃j,B j))
    let K:=connectedComponentIn ((F^[k]) ⁻¹'B (((σ:Fin p→Fin p)^[k]) i)) (b i)
    Nonempty (FilledEnd Y K):=by
  classical
  let F:=criticalIter d c
  let Y:=((F^[k]) ⁻¹'(V\⋃j,B j))
  let j:=((σ:Fin p→Fin p)^[k]) i
  let K:=connectedComponentIn ((F^[k]) ⁻¹'B j) (b i)
  obtain ⟨m,A,idx,w,hAw,hA,hAd,hAU⟩:=actual_fine_island_family hd c k B b hBc (fun i=>(hBconn i).isPreconnected) hBf hBn hb hBd
  have hV'o:IsOpen ((F^[k]) ⁻¹'V):=hV.preimage (return_continuous d c k)
  have hAV(a:Fin m):A a⊆(F^[k]) ⁻¹'V:=by
    rw [(hAw a).2]
    exact (connectedComponentIn_subset _ _).trans (preimage_mono (hBV (idx a)))
  have hE:=actual_filled_end_family A hV'o hVb hVc hAV (fun a=>(hA a).1) (fun a=>(hA a).2.1)
    (fun a=>(hA a).2.2.1) (fun a=>(hA a).2.2.2) hAd
  have hEq:((F^[k]) ⁻¹'V)\⋃a,A a=Y:=by rw [hAU];rfl
  rw [hEq] at hE
  have hBi:(F^[k]) (b i)∈B j:=actual_cycle_iterate_maps σ B hF k i (hb i)
  have hBunion:b i∈⋃a,A a:=by rw [hAU];exact mem_iUnion.mpr ⟨j,hBi⟩
  obtain ⟨a,ha⟩:=mem_iUnion.mp hBunion
  have hxa:(F^[k]) (b i)∈B (idx a):=connectedComponentIn_subset ((F^[k]) ⁻¹'B (idx a)) (w a) ((hAw a).2 ▸ ha)
  have hIdx:idx a=j:=by
    by_contra hne
    exact disjoint_left.mp (hBd _ _ hne) hxa hBi
  have hA':A a=connectedComponentIn ((F^[k]) ⁻¹'B j) (w a):=by rw [(hAw a).2,hIdx]
  have hbComp:b i∈connectedComponentIn ((F^[k]) ⁻¹'B j) (w a):=hA' ▸ ha
  have hAK:A a=K:=hA'.trans (connectedComponentIn_eq hbComp)
  change Nonempty (FilledEnd Y K)
  rw [←hAK]
  exact hE a

/-- Actual periodic physical return maps the entire larger-depth
selected inverse component onto the correct smaller-depth component
at least in the MapsTo sense used by sewing. The phase is required to
return exactly, not merely combinatorially close. -/
theorem actual_depth_periodic_component_maps {d:ℕ}(c:ℂ){p:ℕ}
    (σ:Fin p≃Fin p)(B:Fin p→Set ℂ)(b:Fin p→ℂ)(hb:∀i,b i∈B i)
    (hB:∀i,IsPreconnected (B i))(hF:∀i,MapsTo (criticalIter d c) (B i) (B (σ i)))
    (k t:ℕ)(i:Fin p)(hRet:((σ:Fin p→Fin p)^[t]) i=i):
    let F:=criticalIter d c
    MapsTo (F^[t]) (connectedComponentIn ((F^[k+t]) ⁻¹'B (((σ:Fin p→Fin p)^[k+t]) i)) (b i))
      (connectedComponentIn ((F^[k]) ⁻¹'B (((σ:Fin p→Fin p)^[k]) i)) (b i)):=by
  let F:=criticalIter d c
  let A:=connectedComponentIn ((F^[k]) ⁻¹'B (((σ:Fin p→Fin p)^[k]) i)) (b i)
  have he:=actual_inflated_component_exact_next_depth c σ B hB hF b hb k t i
  dsimp only at he
  rw [hRet] at he
  change MapsTo (F^[t]) (connectedComponentIn ((F^[k+t]) ⁻¹'B (((σ:Fin p→Fin p)^[k+t]) i)) (b i)) A
  rw [←he]
  exact fun z hz=>connectedComponentIn_subset ((F^[t]) ⁻¹'A) (b i) hz

/-- Exact physical exterior domains of the whole filled tower. Positive
postcritical values are assumed in the original full periodic obstacle
union; all deeper targets avoid them by actual forward invariance. -/
theorem actual_depth_regular_cover {d:ℕ}(hd:2≤d)(c:ℂ){p:ℕ}
    (σ:Fin p≃Fin p)(B:Fin p→Set ℂ)(hF:∀i,MapsTo (criticalIter d c) (B i) (B (σ i)))
    {V:Set ℂ}(hV:IsOpen V)(hBc:∀i,IsCompact (B i))
    (hCV:∀t,criticalValueSet d c t⊆⋃j,B j)(k t:ℕ):
    let f:=criticalIter d c
    let Y:=fun k=>((f^[k]) ⁻¹'(V\⋃j,B j))
    let M:MapsTo (f^[t]) (Y (k+t)) (Y k):=fun z hz=>by
      change (f^[k]) ((f^[t]) z)∈V\⋃j,B j
      rwa [←iterate_add_apply]
    IsOpen (Y (k+t))∧(∀z∈Y (k+t),deriv (f^[t]) z≠0)∧IsCoveringMap M.restrict:=by
  let f:=criticalIter d c
  let Y:=fun k=>((f^[k]) ⁻¹'(V\⋃j,B j))
  have hSub:Y k⊆(criticalValueSet d c t)ᶜ:=by
    intro z hz hcv
    obtain ⟨i,hi⟩:=mem_iUnion.mp (hCV t hcv)
    have h: (f^[k]) z∈⋃j,B j:=mem_iUnion.mpr ⟨((σ:Fin p→Fin p)^[k]) i,actual_cycle_iterate_maps σ B hF k i hi⟩
    exact hz.2 h
  have hEq:Y (k+t)=(f^[t]) ⁻¹'Y k:=by
    change ((f^[k+t]) ⁻¹'(V\⋃j,B j))=(f^[t]) ⁻¹'((f^[k]) ⁻¹'(V\⋃j,B j))
    rw [iterate_add];rfl
  have hYo:IsOpen (Y (k+t)):=(hV.sdiff (isClosed_iUnion_of_finite fun i=>(hBc i).isClosed)).preimage (return_continuous d c (k+t))
  refine ⟨hYo,?_,?_⟩
  · intro z hz
    have hz':z∈(f^[t]) ⁻¹'Y k:=hEq ▸ hz
    exact iterate_deriv_ne_zero hd c t (hSub hz')
  · let M:MapsTo (f^[t]) (Y (k+t)) (Y k):=fun z hz=>by
      have hz':z∈(f^[t]) ⁻¹'Y k:=hEq ▸ hz
      exact hz' 
    change IsCoveringMap M.restrict
    exact ((iterate_isCoveringMapOn hd c t).mono hSub).isCoveringMap_restrictPreimage.comp_homeomorph
      (Homeomorph.setCongr hEq)


/-- The exact full positive postcritical orbit is in the actual
periodic compact cycle once c belongs to one true flower. -/
theorem actual_periodic_union_contains_critical_values {d:ℕ}(hd:2≤d)(c:ℂ){p:ℕ}
    (σ:Fin p≃Fin p)(B:Fin p→Set ℂ)(hF:∀i,MapsTo (criticalIter d c) (B i) (B (σ i)))
    {i₀:Fin p}(hc:c∈B i₀):∀t,criticalValueSet d c t⊆⋃j,B j:=by
  intro t z hz
  obtain ⟨m,hm,rfl⟩:=hz
  have hm0:1≤m:=hm.1
  obtain ⟨r,hr⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  subst m
  change (criticalIter d c)^[r+1] 0∈⋃j,B j
  rw [iterate_succ_apply,criticalIter_zero (by omega) c]
  exact mem_iUnion.mpr ⟨((σ:Fin p→Fin p)^[r]) i₀,actual_cycle_iterate_maps σ B hF r i₀ hc⟩

/-- Genuine marked proper analytic return on CHOSEN actual filled
charts at any two nested inverse depths. The exact peripheral degree
is d^s, independent of the absolute period p and existing depth k.
The chosen regular physical mark can be any regular point of the
actual smaller-depth compact component. -/
theorem actual_periodic_filled_tower_return {d:ℕ}(hd:2≤d)(c:ℂ){p:ℕ}
    (σ:Fin p≃Fin p)(B:Fin p→Set ℂ)(b:Fin p→ℂ)(hb:∀i,b i∈B i)
    (hBc:∀i,IsCompact (B i))(hBconn:∀i,IsConnected (B i))(hBf:∀i,IsPreconnected (B i)ᶜ)
    (hBn:∀i,(B i).Nontrivial)(hBd:∀i j,i≠j→Disjoint (B i) (B j))
    (hF:∀i,MapsTo (criticalIter d c) (B i) (B (σ i)))
    {i₀:Fin p}(hc:c∈B i₀)(hCycle:∀i j:Fin p,∃!r:Fin p,((σ:Fin p→Fin p)^[r.val]) i=j)
    {V:Set ℂ}(hV:IsOpen V)(k s:ℕ)(i:Fin p)(hRet:((σ:Fin p→Fin p)^[s*p]) i=i)
    (A:FilledEnd (((criticalIter d c)^[k+s*p]) ⁻¹'(V\⋃j,B j))
      (connectedComponentIn (((criticalIter d c)^[k+s*p]) ⁻¹'B (((σ:Fin p→Fin p)^[k+s*p]) i)) (b i)))
    (E:FilledEnd (((criticalIter d c)^[k]) ⁻¹'(V\⋃j,B j))
      (connectedComponentIn (((criticalIter d c)^[k]) ⁻¹'B (((σ:Fin p→Fin p)^[k]) i)) (b i)))
    {z:ℂ}(hz:z∈connectedComponentIn (((criticalIter d c)^[k]) ⁻¹'B (((σ:Fin p→Fin p)^[k]) i)) (b i))
    (hReg:z∉criticalValueSet d c (s*p)):
    ∃e:ℤ,0<e∧e.toNat=d^s∧∃G:ℂ→ℂ,∃GM:MapsTo G A.D E.D,
      DifferentiableOn ℂ G A.D∧IsProperMap GM.restrict∧MapsTo G A.C E.C∧
      MapsTo G (A.D\A.C) (E.D\E.C)∧
      (∀w∈A.D,E.Q (G w)=((criticalIter d c)^[s*p]) (A.Q w))∧
      ∀w∈E.D\E.C,{v:ℂ|v∈A.D∧G v=w}.ncard=d^s:=by
  classical
  let F:=criticalIter d c
  let t:=s*p
  let Y:=fun k=>((F^[k]) ⁻¹'(V\⋃j,B j))
  have hCV:=actual_periodic_union_contains_critical_values hd c σ B hF hc
  have hM:MapsTo (F^[t]) (Y (k+t)) (Y k):=fun z hz=>by
    change (F^[k]) ((F^[t]) z)∈V\⋃j,B j; rwa [←iterate_add_apply]
  obtain ⟨hYo,hFn,hCov⟩:=actual_depth_regular_cover hd c σ B hF hV hBc hCV k t
  have hK:=actual_depth_periodic_component_maps c σ B b hb (fun i=>(hBconn i).isPreconnected) hF k t i hRet
  obtain ⟨e,he,G,GM,hG,hProp,hGcap,hGann,hRel,hCard⟩:=actual_return_between_filled_ends A E hYo (iterate_holo d c t) hFn hM hCov hK
  have hAvoid:Disjoint (Y k) (criticalValueSet d c t):=by
    rw [disjoint_left];intro w hw hwCV
    obtain ⟨j,hj⟩:=mem_iUnion.mp (hCV t hwCV)
    exact hw.2 (mem_iUnion.mpr ⟨((σ:Fin p→Fin p)^[k]) j,actual_cycle_iterate_maps σ B hF k j hj⟩)
  have hPhys:=actual_filled_peripheral_degree_eq_regular_cap_fiber hd c A E hAvoid GM hG hProp hGcap hGann hRel hCard hz hReg
  have hExact:=actual_full_cycle_between_depths_degree hd c σ B hBc hBconn hBf hBn hBd hF b hb k hc hCycle s i
  have hExact':{w:ℂ|w∈connectedComponentIn (((criticalIter d c)^[k+s*p]) ⁻¹'B (((σ:Fin p→Fin p)^[k+s*p]) i)) (b i)∧
      ((criticalIter d c)^[s*p]) w=z}.ncard=d^s:=hExact z (by rwa [hRet]) hReg
  have hE:e.toNat=d^s:=hPhys.symm.trans hExact'
  exact ⟨e,he,hE,G,GM,hG,hProp,hGcap,hGann,hRel,fun w hw=>(hCard w hw).trans hE⟩

/-- The actual unique full phase itinerary already forces the
positive complete-cycle return, so no separate finite-check hypothesis
is needed at any absolute inverse depth. -/
lemma actual_full_cycle_iterate_return {ι:Type*}(σ:ι≃ι){p:ℕ}
    (hCycle:∀i j:ι,∃!r:Fin p,((σ:ι→ι)^[r.val]) i=j)(s:ℕ)(i:ι):
    ((σ:ι→ι)^[s*p]) i=i:=by
  have hOne(j:ι):((σ:ι→ι)^[p]) j=j:=by
    obtain ⟨r,hr,_⟩:=hCycle (σ j) j
    have hR:((σ:ι→ι)^[r.val+1]) j=j:=by rw [iterate_succ_apply];exact hr
    have hrl:=r.isLt
    have hp:0<p:=lt_of_le_of_lt (Nat.zero_le _) hrl
    have hEq:r.val+1=p:=by
      apply le_antisymm (by omega)
      by_contra hbad
      have hlt:r.val+1<p:=by omega
      obtain ⟨t,_,ht⟩:=hCycle j j
      have ht0:(⟨0,hp⟩:Fin p)=t:=ht _ (by simp)
      have htr:(⟨r.val+1,hlt⟩:Fin p)=t:=ht _ hR
      have he:=congrArg Fin.val (htr.trans ht0.symm)
      have he':r.val+1=0:=he
      omega
    rw [←hEq];exact hR
  induction s with
  | zero=>simp
  | succ s ih=>rw [Nat.succ_mul,iterate_add_apply,hOne,ih]

/-- Every actual periodic pair of filled inverse depths has the
true proper marked degree d^s, without asking for an extra regular
cap-point witness. The old nontrivial connected compact flower is
infinite, whereas only finitely many physical postcritical values
are forbidden; the actual inflated component contains that flower. -/
theorem actual_periodic_filled_tower_return_all {d:ℕ}(hd:2≤d)(c:ℂ){p:ℕ}
    (σ:Fin p≃Fin p)(B:Fin p→Set ℂ)(b:Fin p→ℂ)(hb:∀i,b i∈B i)
    (hBc:∀i,IsCompact (B i))(hBconn:∀i,IsConnected (B i))(hBf:∀i,IsPreconnected (B i)ᶜ)
    (hBn:∀i,(B i).Nontrivial)(hBd:∀i j,i≠j→Disjoint (B i) (B j))
    (hF:∀i,MapsTo (criticalIter d c) (B i) (B (σ i)))
    {i₀:Fin p}(hc:c∈B i₀)(hCycle:∀i j:Fin p,∃!r:Fin p,((σ:Fin p→Fin p)^[r.val]) i=j)
    {V:Set ℂ}(hV:IsOpen V)(k s:ℕ)(i:Fin p)
    (A:FilledEnd (((criticalIter d c)^[k+s*p]) ⁻¹'(V\⋃j,B j))
      (connectedComponentIn (((criticalIter d c)^[k+s*p]) ⁻¹'B (((σ:Fin p→Fin p)^[k+s*p]) i)) (b i)))
    (E:FilledEnd (((criticalIter d c)^[k]) ⁻¹'(V\⋃j,B j))
      (connectedComponentIn (((criticalIter d c)^[k]) ⁻¹'B (((σ:Fin p→Fin p)^[k]) i)) (b i))):
    ∃e:ℤ,0<e∧e.toNat=d^s∧∃G:ℂ→ℂ,∃GM:MapsTo G A.D E.D,
      DifferentiableOn ℂ G A.D∧IsProperMap GM.restrict∧MapsTo G A.C E.C∧
      MapsTo G (A.D\A.C) (E.D\E.C)∧
      (∀w∈A.D,E.Q (G w)=((criticalIter d c)^[s*p]) (A.Q w))∧
      ∀w∈E.D\E.C,{v:ℂ|v∈A.D∧G v=w}.ncard=d^s:=by
  have hCV:(criticalValueSet d c (s*p)).Finite:=(Set.finite_Icc 1 (s*p)).image _
  obtain ⟨z,hz,hReg⟩:=((hBconn i).isPreconnected.infinite_of_nontrivial (hBn i)).exists_notMem_finite hCV
  have hSub:B i⊆connectedComponentIn (((criticalIter d c)^[k]) ⁻¹'B (((σ:Fin p→Fin p)^[k]) i)) (b i):=
    (hBconn i).isPreconnected.subset_connectedComponentIn (hb i) (actual_cycle_iterate_maps σ B hF k i)
  exact actual_periodic_filled_tower_return hd c σ B b hb hBc hBconn hBf hBn hBd hF hc hCycle hV k s i
    (actual_full_cycle_iterate_return σ hCycle s i) A E (hSub hz) hReg

end GeneralMultibrot.ActualPeriodicPhysicalEndTower
