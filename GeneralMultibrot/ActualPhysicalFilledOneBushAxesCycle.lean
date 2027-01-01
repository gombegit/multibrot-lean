/- From one genuine chosen physical filled parent pair, actual
petal/child continua, their complete physical inverse-component
identities, and the genuine original width-derived collar data,
derive the uniform near-anchor canonical peripheral axes.
The normalized disk, full child/petal sets, critical power, both
based covers, marked end system, enlarged child inverse, and
all quantitative analytic constants are constructed, not assumed. -/
module
public import GeneralMultibrot.ActualNormalizedOneBushAxesCycle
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

theorem actual_physical_filled_one_bush_axes_cycle {d q:ℕ}(hd:2≤d)(hq:2≤q)
    {B₀ H y L δ₀ R₀:ℝ}(hB₀:0<B₀)(hy:0<y)(hL0:0≤L)(hδ₀:0<δ₀)(hR₀:1<R₀)
    (hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃C k H' m c δ r:ℝ,0<C∧0<k∧k<1∧0<H'∧0<m∧0<c∧c≤1/2∧0<δ∧0<r∧r<1∧∀{Y Y' K K':Set ℂ}
      (A:FilledEnd Y K)(B:FilledEnd Y' K')(hK:K'⊆K)
      (J:NestedInclusion A B){F:ℂ→ℂ}(R:MarkedReturn A B F d)
      {b:ℂ}(hb:b∈K)(hUnique:∀z∈K,F z=F b→z=b)
      {ι:Type}{N:ι→Filter ℂ}{P₀:ι→ℂ→ℂ}{h₀:ι→ℝ}
      (S₀:Sys Y' N P₀ h₀)(i:ι)(hP:P₀ i=B.P)(hh:h₀ i=B.h)
      (hK'c:IsCompact K')(hK'conn:IsPreconnected K')(hK'f:IsPreconnected K'ᶜ)(hK'n:K'.Nontrivial)
      (hYK:Y'⊆K'ᶜ)(hyh:y<B.h/2)(hW:B.h⁻¹≤B₀)(hH:B.h≤H)
      (T Q:Fin q→Set ℂ)(hTQ:∀j,T j⊆Q j)(hQK:∀j,Q j⊆K')
      (hT:∀j,IsCompact (T j)∧IsPreconnected (T j)∧IsPreconnected (T j)ᶜ∧(T j).Nontrivial)
      (hQ:∀j,IsCompact (Q j)∧IsPreconnected (Q j)∧IsPreconnected (Q j)ᶜ∧(Q j).Nontrivial)
      (hQdis:∀i j,i≠j→Disjoint (Q i) (T j))
      (hFQ:∀j,F '' Q j=Q (childSuccessor hq j))(hFT:∀j,F '' T j=T (childSuccessor hq j))
      (iCrit:Fin q)(hCrit:F b∈T iCrit)
      (hDia:∀j,δ₀*Metric.diam K'≤Metric.diam (T j))
      {φ θ:Fin q→ℂ→ℂ}(E:∀j,ExteriorPair (T j) (φ j) (θ j))
      (hIn:∀j,roundInside (T j) (θ j) R₀⊆K'∪B.P '' S y)
      (hDis:Pairwise (Disjoint on fun j=>roundInside (T j) (θ j) R₀))
      {a:ℂ}(ha:∀j,a∈Q j)(hFix:F a=a)(haOff:∀j,a∉roundInside (T j) (θ j) R₀)
      (hComp:∀j,Q j=connectedComponentIn (F⁻¹'Q (childSuccessor hq j)) a),
      ∃ D₁:DiskCoordinates A.D (A.H b),∃D₂:DiskCoordinates B.D (B.H (F b)),
        (∀z∈ball (0:ℂ) 1,D₂.ψ (R.G (D₁.φ z))=z^d)∧
        let Z:=fun j=>D₂.ψ '' (B.H '' T j)
        let Qn:=fun j=>D₂.ψ '' (B.H '' Q j)
        let X:=physicalDomain (ball (0:ℂ) 1) Z
        ∃ (φ' θ':Fin q→ℂ→ℂ)(P:Option (Fin q)→ℂ→ℂ)(h:Option (Fin q)→ℝ),Sys X (physicalF (ball (0:ℂ) 1) Z) P h∧
          (∀t>0,∃O∈outerF (ball (0:ℂ) 1),O∩X⊆P none '' S (min t (h none)))∧
          (∀j,Z j⊆closedBall (0:ℂ) r∧δ≤Metric.diam (Z j))∧
          (∀j,ExteriorPair (Z j) (φ' j) (θ' j)∧
            UniversalEnd X (𝓝ˢ (Z j)) (θ' j) (P (some j)) (h (some j)))∧
          ∃p p':ℂ→ℂ,Univ X p∧p 0=D₂.ψ (B.H a)∧
          Univ (physicalDomain (ball (0:ℂ) 1) (fun j=>D₁.ψ '' (A.H '' T j))) p'∧p' 0=D₁.ψ (A.H a)∧
          ∃D:BushMiddleDynamics d Z P h p (D₂.ψ∘J.G∘D₁.φ) (D₁.ψ (A.H a)) m H' c k,
          ∃M:(∀j,BasedPetalMark X (Qn j) (Z j) p (P (some j)) (h (some j))),
            (∀j,∃w∈S (h (some j)),w.im=h (some j)/2∧dd 0 ((M j).L.T' w)<C)∧
            ActualPetalCycleWitness (d:=d) (G:=D.G) hq M:=by
  obtain ⟨δ,r,m,ρ,hδ,hr,hr1,hm,hρ,hSize⟩:=actual_filled_pair_normalized_sizes (q:=q) hq
    (H:=H) hB₀ hy hL0 hδ₀ hR₀ hL
  obtain ⟨C,k,H',c,hC,hk,hk1,hH',hc,hc1,hAxes⟩:=actual_normalized_one_bush_axes_cycle hd hq hm hδ hr hr1 hρ hL0 hL
  refine ⟨C,k,H',m,c,δ,r,hC,hk,hk1,hH',hm,hc,hc1,hδ,hr,hr1,?_⟩
  intro Y Y' K K' A B hK J F R b hb hUnique ι N P₀ h₀ S₀ i hP hh hK'c hK'conn hK'f hK'n
    hYK hyh hW hH T Q hTQ hQK hT hQ hQdis hFQ hFT iCrit hCrit hDia φ θ E hIn hDis a ha hFix haOff hComp
  let Tsub:=fun j=>(hTQ j).trans (hQK j)
  have hbC:A.H b∈A.C:=A.HC ▸ mem_image_of_mem _ hb
  have hFb:F b∈K':=Tsub iCrit hCrit
  have hCritEq:R.G (A.H b)=B.H (F b):=actual_marked_return_cap_point A B R hb hFb
  obtain ⟨D₁⟩:=actual_disk_coordinates A.Dopen A.Dsimply A.Dbounded (A.CD hbC)
  obtain ⟨D₂₀⟩:=actual_disk_coordinates B.Dopen B.Dsimply B.Dbounded (R.maps (A.CD hbC))
  obtain ⟨ω,hω,hPow₀⟩:=actual_filled_return_power_normal A B R hb hUnique D₁ D₂₀
  obtain ⟨D₂r,hψ,_⟩:=actual_disk_coordinates_unit_rotate D₂₀ hω
  have hPow:∀z∈ball (0:ℂ) 1,D₂r.ψ (R.G (D₁.φ z))=z^d:=by
    intro z hz
    rw[hψ,hPow₀ z hz,←mul_assoc,inv_mul_cancel₀ (norm_pos_iff.1 (by rw[hω];exact one_pos)),one_mul]
  let D₂:DiskCoordinates B.D (B.H (F b)):=
    ⟨D₂r.ψ,D₂r.φ,D₂r.ψd,D₂r.φd,D₂r.ψb,D₂r.φb,D₂r.left,D₂r.right,
      by rw[←hCritEq];exact D₂r.ψ0,D₂r.φ0.trans hCritEq⟩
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
  have hAoff:∀j,a∉T j:=fun j hj=>haOff j (Or.inl hj)
  obtain ⟨φ',θ',P,h,E',Sys,Conn,AE',hM,hOnto,hZD,hαr,hαgap⟩:=hSize B S₀ i hP hh hK'c hK'conn hK'f hK'n
    hYK hyh hW hH hFb D₂ T Tsub (fun j=>(hT j).1) (fun j=>(hT j).2.1)
    (fun j=>(hT j).2.2.1) (fun j=>(hT j).2.2.2) hDia E hIn hDis hA' haOff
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
  have hKdis:∀i j,i≠j→Disjoint (Kn i) (Kn j):=by
    intro i j hij
    apply disjoint_left.2
    rintro z ⟨u,⟨x,hx,rfl⟩,rfl⟩ ⟨v,⟨w,hw,rfl⟩,he⟩
    have he' :=A.H.injective (D₁.ψb.injOn (hAD _ (hK (Tsub j hw))) (hAD _ (hK (Tsub i hx))) he)
    exact disjoint_left.1 (hQdis i j hij) (hTQ i hx) (he' ▸ hw)
  have hαX:α∈X:=by
    refine ⟨D₂.ψb.mapsTo (hBD a hA'),?_⟩
    intro hu
    obtain ⟨j,⟨v,⟨w,hw,rfl⟩,he⟩⟩:=mem_iUnion.1 hu
    have he':=B.H.injective (D₂.ψb.injOn (hBD _ (Tsub j hw)) (hBD _ hA') he)
    exact hAoff j (he' ▸ hw)
  have hαX':α'∈X':=by
    refine ⟨D₁.ψb.mapsTo (hAD a hAK),?_⟩
    intro hu
    obtain ⟨j,⟨v,⟨w,hw,rfl⟩,he⟩⟩:=mem_iUnion.1 hu
    have he':=A.H.injective (D₁.ψb.injOn (hAD _ (hK (Tsub j hw))) (hAD _ hAK) he)
    exact hAoff j (he' ▸ hw)
  let Holes:PhysicalHoles D Kn:=⟨hq,isOpen_ball,fun j=>(hKprop j).1,fun j=>(hKprop j).2.2.2.2,hKdis⟩
  have hXs:IsPreconnected X':=physical_domain_preconnected Holes
    ((convex_ball (0:ℂ) 1).isSimplyConnected ⟨0,mem_ball_self one_pos⟩)
    (fun j=>(hKprop j).2.1) (fun j=>(hKprop j).2.2.1) (fun j=>(hKprop j).2.2.2.1)
  have hXo:IsOpen X:=isOpen_ball.sdiff (isCompact_iUnion (fun j=>(hZprop j).1)).isClosed
  have hX'o:IsOpen X':=Holes.openDomain
  obtain ⟨p,hpD,hp0,_⟩:=bounded_cover hXo (isBounded_ball.subset sdiff_subset) Conn hαX
  obtain ⟨p',hp'D,hp'0,_⟩:=bounded_cover hX'o (isBounded_ball.subset sdiff_subset) hXs hαX'
  have hp:Univ X p:=⟨hpD.diff,hpD.maps,hpD.der,hpD.lift⟩
  have hp':Univ X' p':=⟨hp'D.diff,hp'D.maps,hp'D.der,hp'D.lift⟩
  obtain ⟨hUo,hUD,hfd,hfm,hfi,hAll,hG⟩:=actual_normalized_pair_all_marks A B hK J (by omega:0<d) R D₁ D₂r hPow
  have hGQ:∀j,(fun z:ℂ=>z^d) '' Bn j=Qn (childSuccessor hq j):=
    fun j=>(hG _ _ (hQK j) (hQK _) (hFQ j)).1
  have hGZ:∀j,(fun z:ℂ=>z^d) '' Kn j=Z (childSuccessor hq j):=
    fun j=>(hG _ _ (Tsub j) (Tsub _) (hFT j)).1
  have hFullQ:∀j,(0:ℂ)∈Qn (childSuccessor hq j)→(fun z:ℂ=>z^d)⁻¹'Qn (childSuccessor hq j)=Bn j:=by
    intro j h0
    exact actual_normalized_critical_petal_full A B hK J hd R D₁ D₂r hPow
      (hQK j) (hQK _) (hQ _).1 (hQ _).2.1 (hQ _).2.2.1 (hQ _).2.2.2 (hFQ j) (ha j) (hComp j) h0
  have h0Z:(0:ℂ)∈Z iCrit:=⟨B.H (F b),mem_image_of_mem _ hCrit,D₂.ψ0⟩
  have hCritical:∀j,(0:ℂ)∈Qn (childSuccessor hq j)→(0:ℂ)∈Z (childSuccessor hq j):=by
    intro j hz
    by_cases he:childSuccessor hq j=iCrit
    · rwa[he]
    · exact False.elim (disjoint_left.1 (hQdisn _ _ he) hz h0Z)
  have hPowα:(α')^d=α:=by
    have h:=hPow α' (hαX'.1)
    change D₂r.ψ (R.G (D₁.φ (D₁.ψ (A.H a))))=(α')^d at h
    rw[D₁.left _ (hAD a hAK),actual_marked_return_cap_point A B R hAK (by rw[hFix];exact hA'),hFix] at h
    exact h.symm
  have hFα:f α'=α:=by
    change D₂.ψ (J.G (D₁.φ (D₁.ψ (A.H a))))=D₂.ψ (B.H a)
    rw[D₁.left _ (hAD a hAK),J.phys _ (J.KO hA')]
  obtain ⟨Dyn,MM,hMM,hCycle⟩:=hAxes Z Qn Bn Kn
    (fun j=>⟨(hZprop j).1,(hZprop j).2.1,(hZprop j).2.2.1,(hZprop j).2.2.2.1⟩)
    (fun j=>⟨(hQprop j).1,⟨(hQprop j).2.2.2.1.nonempty,(hQprop j).2.1⟩,(hQprop j).2.2.1,(hQprop j).2.2.2.1⟩)
    (fun j=>⟨(hKprop j).1,(hKprop j).2.1,(hKprop j).2.2.1,(hKprop j).2.2.2.1⟩)
    (fun j=>(hBprop j).2.1) hTQn hKBn (fun j=>(hQprop j).2.2.2.2) hQdisn
    (fun j=>(hZD j).1) (fun j=>(hZD j).2) iCrit h0Z Sys E' AE' hM hOnto hUo hUD
    hfd hfm hfi (fun j=>(hAll _ (hQK j)).1) (fun j=>(hAll _ (hQK j)).2.1)
    (fun j=>(hAll _ (Tsub j)).2.1) (fun j=>(hAll _ (Tsub j)).2.2)
    hGQ hGZ hFullQ hCritical hp hp' hαX hp0 hp'0 hPowα hFα
    (fun j=>mem_image_of_mem _ (mem_image_of_mem _ (ha j)))
    (fun j=>mem_image_of_mem _ (mem_image_of_mem _ (ha j))) hαr hαgap
  exact ⟨D₁,D₂,hPow,φ',θ',P,h,Sys,hOnto,hZD,fun j=>⟨E' j,AE' j⟩,p,p',hp,hp0,hp',hp'0,Dyn,MM,hMM,hCycle⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
