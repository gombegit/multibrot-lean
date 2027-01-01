/- SOURCE ONLY. Actual inverse collar for the shorter return from
absolute phase i of child j to absolute phase 0 of child j+1,
retaining the actual compact component (including the wrap).
Its geometry is selected before the lifted path, and both marks
are the same old B8 based lines on the corresponding collars. -/
module
public import GeneralMultibrot.ActualB13BasedCrossLowActualCollar
public import GeneralMultibrot.ActualB13RetainedB10ActualTuple
public import GeneralMultibrot.ActualB13InverseCollarLiteralComponent
public import GeneralMultibrot.ActualB13AbsolutePhaseChildImages
public import GeneralMultibrot.ActualPhaseAPetalReturnImages
public import GeneralMultibrot.ActualB13RetainedPhysicalPinLimits
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualDLAllInversePetals GeneralMultibrot.ActualDLInverseCollars
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5000000
local notation "𝔻" => ball (0:ℂ) 1

theorem actual_B13_short_phase_petal_component
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n)):
    let i₀:=b13PinZero T n
    let j':=childSuccessor (T.qBound n).1 j
    let s:=T.p n-i.val
    ∀x∈phasePetal T n i j,
      phasePetal T n i j=connectedComponentIn (((criticalIter d c)^[s])⁻¹'
        phasePetal T n i₀ j') x:=by
  intro i₀ j' s x hx
  let f:=criticalIter d c
  let L:=T.L (n+1)
  let G:=T.G (n+1)
  have hRet:=GeneralMultibrot.ActualLittlePhaseHomeomorph.actual_return_image_little_fill hd L G.Ueq G.Vconn G.Vbounded G.zero
  have hK:=GeneralMultibrot.ActualLittleConnected.actual_littleFill_connected hd (T.p_pos (n+1)) L G.Ueq G.Vbounded G.Vfull G.skip G.zero
  let a:=j.val*T.p n+i.val+1
  have hA:a+s=(j.val+1)*T.p n+1:=by dsimp[a,s];rw[Nat.add_mul,one_mul];omega
  have he:f^[a+s] ''littleFill L=phasePetal T n i₀ j':=by
    rw[hA]
    by_cases hj:j.val+1<T.q n
    · have hs:j'.val=j.val+1:=by simp[j',childSuccessor,hj]
      change f^[(j.val+1)*T.p n+1] ''littleFill L=f^[j'.val*T.p n+0+1] ''littleFill L
      rw[hs,add_zero]
    · have hjq:j.val+1=T.q n:=by have:=j.isLt;omega
      have hs:j'.val=0:=by simp[j',childSuccessor,hj]
      change f^[(j.val+1)*T.p n+1] ''littleFill L=f^[j'.val*T.p n+0+1] ''littleFill L
      rw[hjq,hs,zero_mul,zero_add,zero_add,Nat.mul_comm (T.q n) (T.p n),Nat.add_comm (T.p n*T.q n) 1,iterate_add,image_comp]
      exact congrArg (fun K=>f^[1] ''K) hRet
  have h:=actual_periodic_little_phase_iterated_component hd (T.p_pos (n+1)) L hK.isPreconnected hRet s a x hx
  rw[he] at h
  exact h

theorem actual_B13_short_phase_child_map
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n)):
    MapsTo ((criticalIter d c)^[T.p n-i.val]) (phaseChild T n i j)
      (phaseChild T n (b13PinZero T n) (childSuccessor (T.qBound n).1 j)):=by
  let i₀:=b13PinZero T n
  let f:=criticalIter d c
  let L:=T.L (n+2)
  let G:=T.G (n+2)
  have hRet:=GeneralMultibrot.ActualLittlePhaseHomeomorph.actual_return_image_little_fill hd L G.Ueq G.Vconn G.Vbounded G.zero
  have hZ: f^[i.val] ''phaseChild T n i₀ j=phaseChild T n i j:=
    (actual_phase_zero_child_image T n i j).1
  have hF: f^[T.p n] ''phaseChild T n i₀ j=
      phaseChild T n i₀ (childSuccessor (T.qBound n).1 j):=
    actual_phase_child_return_image (T.qBound n).1 (by have:2≤T.q (n+1):=(T.qBound (n+1)).1;omega) L hRet i₀ j
  change phaseChild T n i j⊆(f^[T.p n-i.val])⁻¹'phaseChild T n i₀ (childSuccessor (T.qBound n).1 j)
  apply image_subset_iff.1
  rw[←hZ,←image_comp,←iterate_add,show T.p n-i.val+i.val=T.p n by have:=i.isLt;omega]
  exact hF.le

structure ShortPhasePetalCollar {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    (V:RetainedB8Tower T hc Hphys m H C)(n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n)) where
  Hs:PhasePetalHostData V n i
  Ht:PhasePetalHostData V n (b13PinZero T n)
  A:InverseCollar d (T.p n-i.val) c (phasePetal T n i j)
    (phasePetal T n (b13PinZero T n) (childSuccessor (T.qBound n).1 j))
    (phaseSafeHost T n i j) (phaseSafeHost T n (b13PinZero T n) (childSuccessor (T.qBound n).1 j))
  comp:A.U=connectedComponentIn (((criticalIter d c)^[T.p n-i.val])⁻¹'A.V) (phaseDivider T n i)
  Ms:PhaseRingOnCollar Hs j A.U
  Mt:PhaseRingOnCollar Ht (childSuccessor (T.qBound n).1 j) A.V

theorem actual_B13_short_phase_petal_collar
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    (V:RetainedB8Tower T hc Hphys m H C)(n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n)):
    Nonempty (ShortPhasePetalCollar V n i j):=by
  let i₀:=b13PinZero T n
  let j':=childSuccessor (T.qBound n).1 j
  let s:=T.p n-i.val
  let f:=criticalIter d c
  obtain ⟨Hs⟩:=actual_phase_petal_host_data V n i
  obtain ⟨Ht⟩:=actual_phase_petal_host_data V n i₀
  have hsA:phaseDivider T n i∈phasePetal T n i j:=(Hs.petals j).2.2.2.2.2.1
  have htA:phaseDivider T n i₀∈phasePetal T n i₀ j':=(Ht.petals j').2.2.2.2.2.1
  obtain ⟨hSo,hSQ⟩:=Hs.safe_open j
  obtain ⟨hTo,hTQ⟩:=Ht.safe_open j'
  have hComp:=actual_B13_short_phase_petal_component T n i j (phaseDivider T n i) hsA
  have hx:f^[s] (phaseDivider T n i)∈phasePetal T n i₀ j':=
    connectedComponentIn_subset ((f^[s])⁻¹'phasePetal T n i₀ j') (phaseDivider T n i) (hComp.subset hsA)
  have hQ:=Ht.petals j'
  obtain ⟨A,hA⟩:=actual_inverse_collar_exists_literal_component hd c hQ.2.1 hQ.2.2.1
    hQ.2.2.2.1 hQ.2.2.2.2.1 hx hSo hTo (hComp ▸ hSQ) hTQ
  have hRel:∃A':InverseCollar d s c (phasePetal T n i j) (phasePetal T n i₀ j')
      (phaseSafeHost T n i j) (phaseSafeHost T n i₀ j'),
      A'.U=connectedComponentIn ((f^[s])⁻¹'A'.V) (phaseDivider T n i):=by
    rw[hComp];exact ⟨A,hA⟩
  obtain ⟨A',hA'⟩:=hRel
  obtain ⟨Ms⟩:=actual_phase_ring_on_collar Hs j A'.openU A'.simplyU A'.boundedU A'.containsK A'.subU
  obtain ⟨Mt⟩:=actual_phase_ring_on_collar Ht j' A'.openV A'.simplyV A'.boundedV A'.containsL A'.subV
  exact ⟨⟨Hs,Ht,A',hA',Ms,Mt⟩⟩

/-- Actual specialisation of the generic selected-low transport.
The collar is constructed here; the only input about the path is
its literal target lower approach and true physical landing,
which the retained round already supplies for the shorter inverse. -/
theorem actual_B13_short_inverse_selected_low
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    (V:RetainedB8Tower T hc Hphys m H C)(n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n))
    {G:ℂ→ℂ}(hGd:DifferentiableOn ℂ G 𝔻)(hGm:MapsTo G 𝔻 𝔻)(hG0:G 0=0)
    (hBack:∀z∈𝔻,(criticalIter d c)^[T.p n-i.val] ((V.W n i).Φ (G z))=(V.W n (b13PinZero T n)).Φ z)
    {γ:ℝ→ℂ}
    (hγ:∀ᶠ t in 𝓝[>] (0:ℝ),γ t∈S ((V.W n (b13PinZero T n)).childH (childSuccessor (T.qBound n).1 j)))
    (hγLow:∀ε>0,∀ᶠ t in 𝓝[>] (0:ℝ),(γ t).im<ε)
    {x:ℂ}(hx:x∈phaseChild T n i j)
    (hLanding:Tendsto (fun t=>(V.W n i).Φ (G (((V.W n (b13PinZero T n)).g (childSuccessor (T.qBound n).1 j)).T' (γ t))))
      (𝓝[>] (0:ℝ)) (𝓝 x)):
    ∀ε>0,∀ᶠ t in 𝓝[>] (0:ℝ),(((V.W n i).g j).T
      (G (((V.W n (b13PinZero T n)).g (childSuccessor (T.qBound n).1 j)).T' (γ t)))).im<ε:=by
  let i₀:=b13PinZero T n
  let j':=childSuccessor (T.qBound n).1 j
  let A:=V.W n i
  let B:=V.W n i₀
  obtain ⟨P⟩:=actual_B13_short_phase_petal_collar V n i j
  let U:=P.A.U
  let W:=P.A.V
  let H₀:=P.Hs
  let H₁:=P.Ht
  let M₀:=P.Ms.M
  let M₁:=P.Mt.M
  have hUhost:U⊆phaseHost T n i:=P.A.subU.trans sdiff_subset
  have hWhost:W⊆phaseHost T n i₀:=P.A.subV.trans sdiff_subset
  have hW₀:MapsTo A.σ (M₀.W\(H₀.g ''phaseChild T n i j)) (U\phaseChild T n i j):=by
    rintro z ⟨hz,hK⟩
    obtain ⟨w,hw,rfl⟩:=P.Ms.host ▸ hz
    rw[H₀.physical _ (hUhost hw)]
    exact ⟨hw,fun h=>hK (mem_image_of_mem _ h)⟩
  have hW₁:MapsTo B.σ (M₁.W\(H₁.g ''phaseChild T n i₀ j')) (W\phaseChild T n i₀ j'):=by
    rintro z ⟨hz,hK⟩
    obtain ⟨w,hw,rfl⟩:=P.Mt.host ▸ hz
    rw[H₁.physical _ (hWhost hw)]
    exact ⟨hw,fun h=>hK (mem_image_of_mem _ h)⟩
  obtain ⟨k₀,hLine₀⟩:=P.Ms.sameLine
  obtain ⟨k₁,hLine₁⟩:=P.Mt.sameLine
  have hK₁W:H₁.g ''phaseChild T n i₀ j'⊆M₁.W:=by
    rw[P.Mt.host]
    exact image_mono ((H₁.children j').1.trans P.A.containsL)
  have hY₁K:Disjoint B.Ω (H₁.g ''phaseChild T n i₀ j'):=by
    rw[H₁.childImage]
    exact disjoint_left.2 (fun z hz hk=>hz.2 (mem_iUnion.2 ⟨j',hk⟩))
  have E:AF B.Ω (𝓝ˢ (H₁.g ''phaseChild T n i₀ j')) (B.childP j') (B.childH j'):=by
    rw[H₁.childImage];exact (B.childEnd j').af
  have hReg:=actual_normalized_filled_projection_regular A.A A.D
  exact actual_B13_based_cross_low_from_actual_collar M₀ M₁ A.cover B.cover
    sdiff_subset sdiff_subset P.comp ((H₀.children j).1.trans P.A.containsK)
    (actual_B13_short_phase_child_map T n i j)
    (H₀.gd.continuousOn.mono hUhost) (H₀.gm.mono_left hUhost) (H₀.gi.mono hUhost)
    (fun z hz=>H₀.physical z (hUhost hz)) P.Ms.host.symm rfl hReg.1 hReg.2
    (B.A.Qdiff.comp B.D.φd B.D.φb.mapsTo).continuousOn hW₁
    (actual_B13_retained_cover_zero V n i) H₀.divider
    hGd hGm hG0 hBack E hK₁W hY₁K (A.g j) (B.g j') hLine₀ hLine₁ hγ hγLow hx hLanding

end GeneralMultibrot.ActualNormalizedFilledEnd
