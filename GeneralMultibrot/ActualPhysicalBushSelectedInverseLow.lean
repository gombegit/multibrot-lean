/- From one genuine chosen physical filled parent pair, actual
petal/child continua, their complete physical inverse-component
identities, and the genuine original width-derived collar data,
derive the uniform near-anchor canonical peripheral axes.
The normalized disk, full child/petal sets, critical power, both
based covers, marked end system, enlarged child inverse, and
all quantitative analytic constants are constructed, not assumed. -/
module
public import GeneralMultibrot.ActualNormalizedOneBushAxesCycle
public import GeneralMultibrot.ActualEnlargedPetalCycleSelectedInverseLow
public import GeneralMultibrot.ActualNormalizedCriticalPetalFull
public import GeneralMultibrot.ActualFilledPairNormalizedSizes
public import GeneralMultibrot.ActualNormalizedOneBushAxes
public import GeneralMultibrot.CanonicalBoundedDomainCover
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.CanonicalHyperbolic GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 6000000

theorem actual_physical_filled_one_bush_selected_inverse_low {d q:ℕ}(hd:2≤d)(hq:2≤q)
    {Y Y' K K':Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' K')(hK:K'⊆K)
    (J:NestedInclusion A B){F:ℂ→ℂ}(R:MarkedReturn A B F d)
    {b:ℂ}(hb:b∈K)
    (T Q:Fin q→Set ℂ)(hTQ:∀j,T j⊆Q j)(hQK:∀j,Q j⊆K')
    (hT:∀j,IsCompact (T j)∧IsPreconnected (T j)∧IsPreconnected (T j)ᶜ∧(T j).Nontrivial)
    (hQ:∀j,IsCompact (Q j)∧IsPreconnected (Q j)∧IsPreconnected (Q j)ᶜ∧(Q j).Nontrivial)
    (hQdis:∀i j,i≠j→Disjoint (Q i) (T j))
    (hFQ:∀j,F '' Q j=Q (childSuccessor hq j))(hFT:∀j,F '' T j=T (childSuccessor hq j))
    (iCrit:Fin q)(hCrit:F b∈T iCrit)
    {a:ℂ}(ha:∀j,a∈Q j)(hFix:F a=a)(haOff:∀j,a∉T j)
    (hComp:∀j,Q j=connectedComponentIn (F⁻¹'Q (childSuccessor hq j)) a)
    (D₁:DiskCoordinates A.D (A.H b))(D₂:DiskCoordinates B.D (B.H (F b)))
    (hPow:∀z∈ball (0:ℂ) 1,D₂.ψ (R.G (D₁.φ z))=z^d)
    {θ:Fin q→ℂ→ℂ}{P:Option (Fin q)→ℂ→ℂ}{h:Option (Fin q)→ℝ}
    {p:ℂ→ℂ}{m H c k:ℝ}
    (hEnd:∀j,UniversalEnd (physicalDomain (ball (0:ℂ) 1) (fun j=>D₂.ψ '' (B.H '' T j)))
      (𝓝ˢ (D₂.ψ '' (B.H '' T j))) (θ j) (P (some j)) (h (some j)))
    (hp:Univ (physicalDomain (ball (0:ℂ) 1) (fun j=>D₂.ψ '' (B.H '' T j))) p)
    (hp0:p 0=D₂.ψ (B.H a))
    (Dyn:BushMiddleDynamics d (fun j=>D₂.ψ '' (B.H '' T j)) P h p
      (D₂.ψ∘J.G∘D₁.φ) (D₁.ψ (A.H a)) m H c k)
    (M:∀j,BasedPetalMark (physicalDomain (ball (0:ℂ) 1) (fun j=>D₂.ψ '' (B.H '' T j)))
      (D₂.ψ '' (B.H '' Q j)) (D₂.ψ '' (B.H '' T j)) p (P (some j)) (h (some j))):
    ∀i:Fin q,∀{ι:Type*}{l:Filter ι}{u:ι→ℂ},
      (∀ᶠ t in l,u t∈S (h (some (childSuccessor hq i))))→
      (∀ε>0,∀ᶠ t in l,(u t).im<ε)→
      (∀O∈𝓝ˢ (D₂.ψ '' (B.H '' T i)),∀ᶠ t in l,p (Dyn.G ((M (childSuccessor hq i)).L.T' (u t)))∈O)→
      ∀ε>0,∀ᶠ t in l,((M i).L.T (Dyn.G ((M (childSuccessor hq i)).L.T' (u t)))).im<ε:=by
  let Tsub:=fun j=>(hTQ j).trans (hQK j)
  let Z:=fun j=>D₂.ψ '' (B.H '' T j)
  let Qn:=fun j=>D₂.ψ '' (B.H '' Q j)
  let Kn:=fun j=>D₁.ψ '' (A.H '' T j)
  let Bn:=fun j=>D₁.ψ '' (A.H '' Q j)
  let D:=ball (0:ℂ) 1
  let X:=physicalDomain D Z
  let X':=physicalDomain D Kn
  let α:=D₂.ψ (B.H a)
  let α':=D₁.ψ (A.H a)
  let f:ℂ→ℂ:=D₂.ψ∘J.G∘D₁.φ
  let U:=D₁.ψ '' (A.H '' J.O)
  have hA':a∈K':=hQK iCrit (ha iCrit)
  have hAK:a∈K:=hK hA'
  have hZprop(j:Fin q):IsCompact (Z j)∧IsPreconnected (Z j)∧IsPreconnected (Z j)ᶜ∧(Z j).Nontrivial∧Z j⊆D:=
    actual_normalized_filled_child_topology B D₂ (Tsub j) (hT j).1 (hT j).2.1 (hT j).2.2.1 (hT j).2.2.2
  have hQprop(j:Fin q):IsCompact (Qn j)∧IsPreconnected (Qn j)∧IsPreconnected (Qn j)ᶜ∧(Qn j).Nontrivial∧Qn j⊆D:=
    actual_normalized_filled_child_topology B D₂ (hQK j) (hQ j).1 (hQ j).2.1 (hQ j).2.2.1 (hQ j).2.2.2
  have hKprop(j:Fin q):IsCompact (Kn j)∧IsPreconnected (Kn j)∧IsPreconnected (Kn j)ᶜ∧(Kn j).Nontrivial∧Kn j⊆D:=
    actual_normalized_filled_child_topology A D₁ ((Tsub j).trans hK) (hT j).1 (hT j).2.1 (hT j).2.2.1 (hT j).2.2.2
  have hBprop(j:Fin q):IsCompact (Bn j)∧IsPreconnected (Bn j)∧IsPreconnected (Bn j)ᶜ∧(Bn j).Nontrivial∧Bn j⊆D:=
    actual_normalized_filled_child_topology A D₁ ((hQK j).trans hK) (hQ j).1 (hQ j).2.1 (hQ j).2.2.1 (hQ j).2.2.2
  have hTQn:∀j,Z j⊆Qn j:=fun j=>image_mono (image_mono (hTQ j))
  have hKBn:∀j,Kn j⊆Bn j:=fun j=>image_mono (image_mono (hTQ j))
  have hBD:∀x∈K',B.H x∈B.D:=fun x hx=>B.CD (B.HC ▸ mem_image_of_mem _ hx)
  have hAD:∀x∈K,A.H x∈A.D:=fun x hx=>A.CD (A.HC ▸ mem_image_of_mem _ hx)
  have hQdisn:∀i j,i≠j→Disjoint (Qn i) (Z j):=by
    intro i j hij
    apply disjoint_left.2
    rintro z ⟨u,⟨x,hx,rfl⟩,rfl⟩ ⟨v,⟨w,hw,rfl⟩,he⟩
    have he' :=B.H.injective (D₂.ψb.injOn (hBD _ (Tsub j hw)) (hBD _ (hQK i hx)) he)
    exact disjoint_left.1 (hQdis i j hij) hx (he' ▸ hw)
  obtain ⟨hUo,hUD,hfd,hfm,hfi,hAll,hG⟩:=actual_normalized_pair_all_marks A B hK J (by omega:0<d) R D₁ D₂ hPow
  have hGQ:∀j,(fun z:ℂ=>z^d) '' Bn j=Qn (childSuccessor hq j):=
    fun j=>(hG _ _ (hQK j) (hQK _) (hFQ j)).1
  have hGZ:∀j,(fun z:ℂ=>z^d) '' Kn j=Z (childSuccessor hq j):=
    fun j=>(hG _ _ (Tsub j) (Tsub _) (hFT j)).1
  have hFullQ:∀j,(0:ℂ)∈Qn (childSuccessor hq j)→(fun z:ℂ=>z^d)⁻¹'Qn (childSuccessor hq j)=Bn j:=by
    intro j h0
    exact actual_normalized_critical_petal_full A B hK J hd R D₁ D₂ hPow
      (hQK j) (hQK _) (hQ _).1 (hQ _).2.1 (hQ _).2.2.1 (hQ _).2.2.2 (hFQ j) (ha j) (hComp j) h0
  have h0Z:(0:ℂ)∈Z iCrit:=⟨B.H (F b),mem_image_of_mem _ hCrit,D₂.ψ0⟩
  have hCritical:∀j,(0:ℂ)∈Qn (childSuccessor hq j)→(0:ℂ)∈Z (childSuccessor hq j):=by
    intro j hz
    by_cases he:childSuccessor hq j=iCrit
    · rwa[he]
    · exact False.elim (disjoint_left.1 (hQdisn _ _ he) hz h0Z)
  have hAnchor:∀i,p 0∈Qn i:=by
    intro i
    rw[hp0]
    exact mem_image_of_mem _ (mem_image_of_mem _ (ha i))
  have hBaseB:∀i,Dyn.V 0∈Bn i:=by
    intro i
    rw[Dyn.Vzero]
    exact mem_image_of_mem _ (mem_image_of_mem _ (ha i))
  have hPreU:∀i,U∩f⁻¹'Z i=Kn i:=by
    intro i
    apply subset_antisymm ?_ ?_
    · exact (inter_subset_inter_left _ hUD).trans ((hAll _ (Tsub i)).2.2).le
    · intro x hx
      have hPre:x∈ball (0:ℂ) 1∩f⁻¹'Z i:=by
        change x∈ball (0:ℂ) 1∩(D₂.ψ∘J.G∘D₁.φ)⁻¹'(D₂.ψ '' (B.H '' T i))
        rw[(hAll _ (Tsub i)).2.2]
        exact hx
      exact ⟨(hAll _ (Tsub i)).1 hx,hPre.2⟩
  have hpU:UnboundedCuspTheory.Univ X p:=⟨hp.diff,hp.maps,hp.deriv_ne,hp.lift⟩
  exact actual_enlarged_petal_cycle_selected_inverse_low hd hq Z Qn Bn Kn
    (fun j=>⟨(hZprop j).1,(hZprop j).2.1,(hZprop j).2.2.1,(hZprop j).2.2.2.1⟩)
    (fun j=>⟨(hQprop j).1,⟨(hQprop j).2.2.2.1.nonempty,(hQprop j).2.1⟩,(hQprop j).2.2.1,(hQprop j).2.2.2.1⟩)
    (fun j=>⟨(hKprop j).1,(hKprop j).2.1,(hKprop j).2.2.1,(hKprop j).2.2.2.1⟩)
    (fun j=>(hBprop j).2.1) hTQn hKBn (fun j=>(hQprop j).2.2.2.2) hQdisn
    iCrit h0Z hpU hEnd hAnchor hUo hUD Dyn.Vdiff Dyn.Gdiff Dyn.Gmaps Dyn.Gzero Dyn.power Dyn.compose
    (hfd.mono hUD) hfi (hfm.mono_left hUD) (fun j=>(hAll _ (hQK j)).1) hBaseB
    (fun j=>(hAll _ (hQK j)).2.1) (fun j=>(hAll _ (Tsub j)).2.1) hPreU hGQ hGZ hFullQ hCritical M

end GeneralMultibrot.ActualNormalizedFilledEnd
