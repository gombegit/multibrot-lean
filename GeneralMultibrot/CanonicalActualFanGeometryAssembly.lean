/-
Private general-degree Multibrot AL6.3. Simultaneously derive the
actual ordinary fan blocks, their pairwise disjoint physical
sectors, and small simply connected avoiding fan neighborhoods
for the entire d-way attached fan family. Inputs are the actual
physical compact fans, their true inverse-sector ray pairs and a
chosen genuine periodic vertical access avoiding their tips.
No binary fan count or ordinary mark placement is assumed.
-/
module
public import GeneralMultibrot.CanonicalActualDynamicalFan
public import GeneralMultibrot.CanonicalActualFanSectorDisjoint
public import GeneralMultibrot.CanonicalActualFanGapPhysicalReplacement

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ExteriorWinding (exterior)
noncomputable section
namespace GeneralMultibrot.CanonicalActualFanGeometryAssembly
set_option maxHeartbeats 1800000

/-- The actual d-way fan geometry supplies every needed ordinary
fan interval and an actual simply connected local fan neighborhood.
The resulting D_i avoid the old periodic material AND the chosen
vertical access, and contain the entire punctured true fan. -/
theorem actual_fan_geometry_assembly {d m:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {K W M:Set ℂ}{F:Fin m→Set ℂ}{p:Fin m→ℂ}
    (hK:IsCompact K)(hKF:K⊆filledJuliaSet d c)(hKfull:IsPreconnected Kᶜ)
    (hKnc:∀i,IsPreconnected (K\{p i}))
    (hF:∀i,F i⊆filledJuliaSet d c)(hFc:∀i,IsPreconnected (F i))
    (hFcompact:∀i,IsCompact (F i))(hFfull:∀i,IsPreconnected (F i)ᶜ)
    (hFnon:∀i,(F i).Nontrivial)(hAttach:∀i,K∩F i={p i})
    (hDis:Pairwise fun i j=>Disjoint (F i) (F j))(hpm:∀i,p i∈M)
    (a b:Fin m→ℝ)(hab:∀i,a i<b i)(hb1:∀i,b i<a i+1)
    (ha:∀i,Tendsto (fun t=>physicalStrip hd c (t,a i)) (𝓝[>] 0) (𝓝 (p i)))
    (hb:∀i,Tendsto (fun t=>physicalStrip hd c (t,b i)) (𝓝[>] 0) (𝓝 (p i)))
    (hOther:∀i,∃z∈K\{p i},z∈connectedComponentIn (actualClosedRay hd c (a i) (p i)∪actualClosedRay hd c (b i) (p i))ᶜ
      (physicalStrip hd c (1,(b i+a i+1)/2)))
    (hFan:∀i,F i\{p i}⊆connectedComponentIn (actualClosedRay hd c (a i) (p i)∪actualClosedRay hd c (b i) (p i))ᶜ
      (physicalStrip hd c (1,(a i+b i)/2)))
    (hW:IsOpen W)(hKW:K⊆W)(hFW:∀i,F i⊆W)
    {η:ℝ→ℂ}(hη:Continuous η)(hη0:η 0∈K)(hηp:∀i,η 0≠p i)
    (hηout:∀t∈Ioc 0 1,η t∈Kᶜ)(hηF:∀i,Disjoint (F i) (η '' Icc 0 1))
    {φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)
    {ψ ξ Q:ℂ→ℂ}{k:ℝ}(E':ExteriorPair (K∪⋃j,F j) ψ ξ)(R:ReflectedOrdinaryEnd ξ Q k):
    let A:=K∪⋃j,F j
    let U:=fun i:Fin m=>connectedComponentIn (actualClosedRay hd c (a i) (p i)∪actualClosedRay hd c (b i) (p i))ᶜ
      (physicalStrip hd c (1,(a i+b i)/2))
    Injective p∧Pairwise (fun i j=>Disjoint (U i) (U j))∧
      ∃I:∀i,PhysicalFanInterval hd c A M (U i) (φ:=ψ) R (p i),∃D:Fin m→Set ℂ,
        ∀i,IsOpen (D i)∧IsSimplyConnected (D i)∧F i\{p i}⊆D i∧D i⊆(W\K)\(η '' Icc 0 1)∧
        ∃ε>0,∀w∈exterior,‖w‖<Real.exp ε→ψ w∈U i→ greenPotential d c (ψ w)<2→ψ w∈D i:=by
  dsimp only
  let A:=K∪⋃j,F j
  let U:=fun i:Fin m=>connectedComponentIn (actualClosedRay hd c (a i) (p i)∪actualClosedRay hd c (b i) (p i))ᶜ
      (physicalStrip hd c (1,(a i+b i)/2))
  have hPt(i:Fin m):p i∈K∩F i:=by rw [hAttach];exact mem_singleton _
  have hpi:Injective p:=by
    intro i j he
    by_contra hn
    exact disjoint_left.1 (hDis hn) (hPt i).2 (he.symm ▸ (hPt j).2)
  have hNon(i:Fin m):(F i\{p i}).Nonempty:=by
    obtain ⟨x,hx,y,hy,hxy⟩:=hFnon i
    by_cases he:x=p i
    · exact ⟨y,hy,by simpa using (he ▸ hxy).symm⟩
    · exact ⟨x,hx,by simpa using he⟩
  have hU:=actual_attached_fan_sectors_disjoint hd hc hKF hKnc hF hFc hNon hAttach hDis a b hab hb1 ha hb hOther hFan
  have hAc:IsCompact A:=hK.union (isCompact_iUnion hFcompact)
  have hAF:A⊆filledJuliaSet d c:=union_subset hKF (iUnion_subset hF)
  have hIK(i:Fin m):Nonempty (PhysicalFanInterval hd c A M (U i) (φ:=ψ) R (p i)):=by
    obtain ⟨x,hx⟩:=hNon i
    obtain ⟨y,hy,hyU⟩:=hOther i
    exact actual_physical_fan_interval hd hc (hab i) (hb1 i) (ha i) (hb i) E' hAc hAF (Or.inl (hPt i).1) (hpm i) R
      ⟨x,Or.inr (mem_iUnion.2 ⟨i,hx.1⟩),hFan i hx⟩ ⟨y,Or.inl hy.1,hyU⟩
  let I:=fun i=>Classical.choice (hIK i)
  have hEach(i:Fin m):∃D:Set ℂ,IsOpen D∧IsSimplyConnected D∧F i\{p i}⊆D∧D⊆(W\K)\(η '' Icc 0 1)∧
        ∃ε>0,∀w∈exterior,‖w‖<Real.exp ε→ψ w∈U i→ greenPotential d c (ψ w)<2→ψ w∈D:=by
    obtain ⟨z,hz,hzW⟩:=hOther i
    obtain ⟨_,D,_,hDo,hDs,hDF,hDSub,_,hCap⟩:=actual_marked_dynamical_fan_avoidance hd hc (hab i) (hb1 i) (ha i) (hb i)
      E hK hKF hKfull rfl (hKnc i) hF hFc (hFcompact i) (hFfull i) (hFnon i)
      hAttach hDis hz hzW (hFan i) hW hKW (hFW i) hη hη0 (hηp i) hηout (hηF i)
    obtain ⟨ε,hε,hεD⟩:=hCap ψ ξ E'
    exact ⟨D,hDo,hDs,hDF,hDSub,ε,hε,fun w hw hwR hwU hwH=>hεD w hw hwR ⟨hwU,hwH⟩⟩
  choose D hD using hEach
  exact ⟨hpi,hU,I,D,hD⟩

end GeneralMultibrot.CanonicalActualFanGeometryAssembly
