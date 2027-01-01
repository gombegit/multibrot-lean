/- Carry a genuine one-hole characteristic cap onto the SAME
retained B8 native peripheral line, based exactly at normalized
disk 0. The deck displacement, not an arbitrary selected chart
or physical endpoint, gives the uniform hyperbolic cost. -/
module
public import GeneralMultibrot.ActualB13FiniteCapChains
public import GeneralMultibrot.ActualB13CharacteristicCapRingDeck
public import GeneralMultibrot.ActualB13NestedRingBasedLineRetained
public import GeneralMultibrot.ActualBasedDeckTurnBound
public import GeneralMultibrot.ActualB13PhaseHostData
public import GeneralMultibrot.ActualMotionCircularStrip
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.ActualLocalInnerEndTransport
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualSectorJordanApproach GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCircleEnergySeparation (ActualLiftedEnd)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
local notation "𝔻"=>ball (0:ℂ) 1
set_option maxHeartbeats 5500000

theorem actual_physical_ring_loop_retained_native_turn
    {W Q K Y:Set ℂ}(hW:IsOpen W)(hWs:IsSimplyConnected W)(hWb:IsBounded W)
    (hQ:IsCompact Q)(hQc:IsPreconnected Q)(hQf:IsPreconnected Qᶜ)(hQn:Q.Nontrivial)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hKQ:K⊆Q)(hQW:Q⊆W)(A:RingCoordinates W K)
    {g:ℂ→ℂ}(hgd:DifferentiableOn ℂ g W)(hgi:InjOn g W)(hgb:IsBounded (g ''W))
    (hY:g '' (W\K)⊆Y)
    {p P θ:ℂ→ℂ}{h:ℝ}(hp:Univ Y p)(E:UniversalEnd Y (𝓝ˢ (g ''K)) θ P h)
    {a:ℂ}(ha:a∈Q\K)(haP:g a=p 0)
    (M:BasedPetalMark Y (g ''Q) (g ''K) p P h)
    {J:ℝ→ℂ}(hJ:FullPath (W\K) a a J)
    {x:ℂ}(hx:x∈K)(hWind:wind J x=1∨wind J x= -1)
    {m C:ℝ}(hm:0<m)(hmh:m≤h){w:ℂ}(hw:w∈S h)(hwi:w.im=h/2)
    (hNear:dd 0 (M.L.T' w)≤C):
    ∃k:ℤ,(k=1∨k= -1)∧∃γ:ℝ→ℂ,
      FullPath 𝔻 0 (M.L.T' (M.L.T 0+k)) γ∧
      (∀t∈I₁,p (γ t)=g (J t))∧
      dd 0 (γ 1)≤2*C+π*|(k:ℝ)|/m:=by
  let K':=g ''K
  let Q':=g ''Q
  have hKW:=hKQ.trans hQW
  obtain ⟨z,hz,hza⟩:=A.chart.af.surj a ⟨hQW ha.1,ha.2⟩
  obtain ⟨l,k,hL,hProj⟩:=actual_ring_closed_pinned_lift hW hK A hJ hz hza
  have hWind' :=actual_ring_lift_deck_exact_wind A hx hL hProj
  have hk:k=1∨k= -1:=by
    rcases hWind with h|h
    · right
      have H:(k:ℂ)=(-1:ℂ):=by rw[h] at hWind';linear_combination hWind'
      exact_mod_cast H
    · left
      have H:(k:ℂ)=(1:ℂ):=by rw[h] at hWind';linear_combination hWind'
      exact_mod_cast H
  obtain ⟨hK'c,hK'conn,hK'f,hK'n⟩:=actual_univalent_image_full_ring A hW hWs hKW hK hKc hKn hgd hgi hgb
  obtain ⟨B⟩:=actual_ring_coordinates_exists hW hWs hWb hQ hQc hQf hQn hQW
  obtain ⟨hQ'c,hQ'conn,hQ'f,hQ'n⟩:=actual_univalent_image_full_ring B hW hWs hQW hQ hQc hQn hgd hgi hgb
  have hK'Q':K'⊆Q':=image_mono hKQ
  have hCap:MapsTo g K K':=mapsTo_image _ _
  have hEnd:=GeneralMultibrot.ActualFineReturnPeripheralDegree.actual_local_physical_cover_end_approach hW sdiff_subset hKW hgd.continuousOn hCap A.chart.af
  have hLoc:∃τ>0,InjOn g (A.P '' S τ):=by
    refine ⟨A.h/2,half_pos A.chart.af.h_pos,hgi.mono ?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact (A.chart.af.maps (CanonicalIdeal.half_sub A.chart.af.h_pos hu)).1
  obtain ⟨T⟩:=actual_inner_end_transport_from_local_injectivity A.chart E
    (hgd.mono sdiff_subset) (fun z hz=>hY (mem_image_of_mem _ hz)) hEnd hLoc
  have hzaP:g (A.P z)=p 0:=by rw[hza,haP]
  obtain ⟨L,hL0,hL'⟩:=GeneralMultibrot.ActualCircleEnergySeparation.actual_lifted_end_chart hp E.af h00 (T.m hz)
    (by rw[T.c _ hz,hzaP])
  obtain ⟨B',R',L',b',hb',hb'P,hb'Pin,n,hn⟩:=
    actual_petal_image_based_line A hW hWs hKW hK'c hK'conn hK'f hK'n hgd hgi hgb
      (rfl:g ''K=K') hY hp E T L hz hzaP hL'
  have hW'o:IsOpen (g ''W):=TauCeti.isOpen_image_of_differentiableOn_of_injOn hW hgd hgi
  have hW'Y:g ''W\K'⊆Y:=by
    rintro v ⟨⟨u,hu,rfl⟩,hno⟩
    exact hY ⟨u,⟨hu,fun h=>hno (mem_image_of_mem _ h)⟩,rfl⟩
  let M':BasedPetalMark Y Q' K' p P h:=
    ⟨g ''W,hW'o,image_mono hQW,hW'Y,B',R',L',b',hb',hb'P,hb'Pin⟩
  have hp0:p 0∈Q'\K':=by
    refine ⟨haP ▸ mem_image_of_mem g ha.1,?_⟩
    rintro ⟨u,hu,huP⟩
    have hu':u=a:=hgi (hKW hu) (hQW ha.1) (huP.trans haP.symm)
    exact ha.2 (hu' ▸ hu)
  obtain ⟨m',hm'⟩:=actual_based_petal_marks_translate hQ'c hQ'conn hQ'f hQ'n hK'c hK'conn hK'f hK'n
    hK'Q' hp E.af hp0 M M'
  let shift:ℤ:=n-m'
  have hLine:∀v∈S h,M.L.T' (v+shift)=L.T' v:=by
    intro v hv
    rw[hm' _ (add_mem hv shift),hn _ hv]
    change M'.L.T' (v+(shift:ℂ)+m')=M'.L.T' (v+n)
    congr 1
    dsimp[shift];push_cast;ring
  let u₀:=T.T z+shift
  have hu:u₀∈S h:=add_mem (T.m hz) shift
  have hPin:M.L.T' u₀=0:=(hLine _ (T.m hz)).trans hL'
  have hU:M.L.T 0=u₀:=by rw[←hPin];exact M.L.right _ hu
  let γ:ℝ→ℂ:=fun t=>M.L.T' (T.T (l t)+shift)
  have hγ:FullPath 𝔻 0 (M.L.T' (M.L.T 0+k)) γ:=by
    refine ⟨M.L.diff'.continuousOn.comp ((T.d.add_const _).continuousOn.comp hL.1 hL.2.1)
      (fun t ht=>add_mem (T.m (hL.2.1 ht)) shift),?_,?_,?_⟩
    · intro t ht
      exact M.L.maps' (add_mem (T.m (hL.2.1 ht)) shift)
    · change M.L.T' (T.T (l 0)+shift)=0
      rw[hL.2.2.1];exact hPin
    · change M.L.T' (T.T (l 1)+shift)=M.L.T' (M.L.T 0+k)
      rw[hL.2.2.2,actual_nested_lift_period_int T.per z hz k,hU]
      congr 1
      ring
  have hγP:∀t∈I₁,p (γ t)=g (J t):=by
    intro t ht
    dsimp[γ]
    rw[hLine _ (T.m (hL.2.1 ht))]
    have h:=L.proj _ (L.maps' (T.m (hL.2.1 ht)))
    rw[L.right _ (T.m (hL.2.1 ht)),T.c _ (hL.2.1 ht),hProj _ ht] at h
    exact h.symm
  refine ⟨k,hk,γ,hγ,hγP,?_⟩
  rw[hγ.2.2.2]
  exact actual_based_deck_turn_bound hm hmh M.L hw hwi hNear k

/-- Explicit normalized target-set aliases keep the actual retained
M object untouched while the physical host section identifies Q,K. -/
theorem actual_ring_retained_native_turn_named_images
    {W Q K Y Q' K':Set ℂ}(hW:IsOpen W)(hWs:IsSimplyConnected W)(hWb:IsBounded W)
    (hQ:IsCompact Q)(hQc:IsPreconnected Q)(hQf:IsPreconnected Qᶜ)(hQn:Q.Nontrivial)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hKQ:K⊆Q)(hQW:Q⊆W)(A:RingCoordinates W K)
    {g:ℂ→ℂ}(hgd:DifferentiableOn ℂ g W)(hgi:InjOn g W)(hgb:IsBounded (g ''W))
    (hY:g '' (W\K)⊆Y)(hQeq:g ''Q=Q')(hKeq:g ''K=K')
    {p P θ:ℂ→ℂ}{h:ℝ}(hp:Univ Y p)(E:UniversalEnd Y (𝓝ˢ K') θ P h)
    {a:ℂ}(ha:a∈Q\K)(haP:g a=p 0)
    (M:BasedPetalMark Y Q' K' p P h)
    {J:ℝ→ℂ}(hJ:FullPath (W\K) a a J)
    {x:ℂ}(hx:x∈K)(hWind:wind J x=1∨wind J x= -1)
    {m C:ℝ}(hm:0<m)(hmh:m≤h){w:ℂ}(hw:w∈S h)(hwi:w.im=h/2)
    (hNear:dd 0 (M.L.T' w)≤C):
    ∃k:ℤ,(k=1∨k= -1)∧∃γ:ℝ→ℂ,
      FullPath 𝔻 0 (M.L.T' (M.L.T 0+k)) γ∧
      (∀t∈I₁,p (γ t)=g (J t))∧
      dd 0 (γ 1)≤2*C+π*|(k:ℝ)|/m:=by
  subst Q';subst K'
  exact actual_physical_ring_loop_retained_native_turn hW hWs hWb hQ hQc hQf hQn hK hKc hKf hKn
    hKQ hQW A hgd hgi hgb hY hp E ha haP M hJ hx hWind hm hmh hw hwi hNear

/-- ACTUAL value phase, no independent mark or ring on a fictitious
petal. The native endpoint and physical projection are literally
the retained V.W.g j and V.W.Φ, respectively. -/
theorem actual_value_characteristic_cap_retained_B8_turn
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    (V:RetainedB8Tower T hc Hphys m H C)(hm:0<m)
    (n:ℕ){r:ℝ}(hr:0<r)(hr₁:r<1):
    let i:Fin (T.p n):=⟨0,T.p_pos n⟩
    let j:Fin (T.q n):=⟨0,by have:2≤T.q n:=(T.qBound n).1;omega⟩
    let J:=fun t:ℝ=>capLoop hd c (T.cell (n+1)).A (T.cell (n+1)).B r (T.cell (n+1)).y (3*t)
    let W:=V.W n i
    ∃k:ℤ,(k=1∨k= -1)∧∃γ:ℝ→ℂ,
      FullPath 𝔻 0 ((W.g j).T' ((W.g j).T 0+k)) γ∧
      (∀t∈I₁,W.Φ (γ t)=J t)∧
      dd 0 (γ 1)≤2*C+π*|(k:ℝ)|/m:=by
  intro i j J W
  let Q:=phasePetal T n i j
  let K:=phaseChild T n i j
  let a:ℂ:=(T.cell (n+1)).y
  obtain ⟨U,hUo,hUs,hUb,hKU,hQU,hUHost,hDis,hPost,hJ,R,ε,hε,hWind⟩:=
    actual_value_characteristic_cap_child_ring T hc n hr hr₁
  obtain ⟨A⟩:=actual_phase_petal_host_data V n i
  have hSafe:U⊆phaseSafeHost T n i j:=by
    intro z hz
    refine ⟨hUHost hz,?_⟩
    intro he
    obtain ⟨k,hk⟩:=mem_iUnion.1 he
    exact disjoint_left.1 (hDis k.val k.property) hz hk
  have hFree:A.g '' (U\K)⊆W.Ω:=by
    rintro v ⟨u,hu,rfl⟩
    apply A.free_image j hSafe
    refine ⟨mem_image_of_mem _ hu.1,?_⟩
    rintro ⟨z,hz,hzEq⟩
    have hza:z=u:=A.gi (A.hostPetals ((A.petals j).1 ((A.children j).1 hz)))
      (hUHost hu.1) hzEq
    exact hu.2 (hza ▸ hz)
  have hgd:=A.gd.mono hUHost
  have hgi:=A.gi.mono hUHost
  have hgb:IsBounded (A.g ''U):=isBounded_ball.subset
    (show A.g ''U⊆𝔻 from image_subset_iff.2 (A.gm.mono_left hUHost))
  have ha:a∈Q\K:=by simpa[a,i,Q,K,phaseDivider] using (A.petals j).2.2.2.2.2
  have haP:A.g a=W.p 0:=by simpa[a,i,phaseDivider,W] using A.divider
  have hKFull:K.Nontrivial:=(A.children j).2.2.2.2
  obtain ⟨x,hx⟩:=hKFull.nonempty
  have hwSign:wind J x=1∨wind J x= -1:=by rw[hWind _ hx];exact hε
  obtain ⟨w,hw,hwi,hNear⟩:=W.hNear j
  let Data:=(V.full n i).data
  obtain ⟨k,hk,γ,hγ,hγP,hBound⟩:=actual_ring_retained_native_turn_named_images
    hUo hUs hUb (A.petals j).2.1 (A.petals j).2.2.1 (A.petals j).2.2.2.1 (A.petals j).2.2.2.2.1
    (A.children j).2.1 (A.children j).2.2.1 (A.children j).2.2.2.1 hKFull
    (A.children j).1 hQU R hgd hgi hgb hFree (A.petalImage j) (A.childImage j)
    W.cover (W.childEnd j) ha haP (Data.M j) hJ hx hwSign hm (W.hHeight j).1 hw hwi hNear
  refine ⟨k,hk,γ,hγ,?_,hBound⟩
  intro t ht
  change W.σ (W.p (γ t))=J t
  rw[hγP t ht,A.physical _ (hUHost (hJ.2.1 ht).1)]

/-- Repeating the SAME true cap loop m times adds precisely its
native integer shift m*k. Each stroke is the actual strip deck
translate of the previous stroke, not a newly chosen disk lift.
The based-deck metric cost is uniform in the tower depth. -/
theorem actual_repeat_retained_native_cap
    {Y:Set ℂ}{N:Filter ℂ}{p P:ℂ→ℂ}{h:ℝ}(E:AF Y N P h)(L:ActualLiftedEnd p P h)
    {a:ℂ}{γ J:ℝ→ℂ}{F:ℂ→ℂ}{k:ℤ}
    (hγ:FullPath 𝔻 0 (L.T' (L.T 0+k)) γ)
    (hProj:∀t∈I₁,F (p (γ t))=J t)(ha:F (p 0)=a)
    {m C:ℝ}(hm:0<m)(hmh:m≤h){w:ℂ}(hw:w∈S h)(hwi:w.im=h/2)
    (hNear:dd 0 (L.T' w)≤C)(r:ℕ):
    ∃Γ:ℝ→ℂ,FullPath 𝔻 0 (L.T' (L.T 0+((r:ℤ)*k:ℤ))) Γ∧
      (∀t∈I₁,F (p (Γ t))=capChain a (fun _=>J) r t)∧
      dd 0 (Γ 1)≤2*C+π*|((r:ℝ)*(k:ℝ))|/m:=by
  let D:ℕ→ℂ→ℂ:=fun j z=>L.T' (L.T z+((j:ℤ)*k:ℤ))
  let x:ℕ→ℂ:=fun j=>D j 0
  let δ:ℕ→ℝ→ℂ:=fun j=>D j∘γ
  have h0:(0:ℂ)∈𝔻:=by simp
  have hD0:D 0 0=0:=by simp[D,L.left _ h0]
  have hDm(j:ℕ):MapsTo (D j) 𝔻 𝔻:=fun z hz=>L.maps' (add_mem (L.maps hz) _)
  have hDc(j:ℕ):ContinuousOn (D j) 𝔻:=
    L.diff'.continuousOn.comp (L.diff.add_const _).continuousOn
      (fun z hz=>add_mem (L.maps hz) _)
  have hDP(j:ℕ){z:ℂ}(hz:z∈𝔻):p (D j z)=p z:=by
    have h1:=L.proj _ (hDm j hz)
    rw[L.right _ (add_mem (L.maps hz) _)] at h1
    have h2:=GeneralMultibrot.ActualMotionCircularStrip.per_int
      (f:=P) (c:=0) (fun z hz=>by simpa using E.per hz (1:ℤ)) (L.maps hz) ((j:ℤ)*k)
    rw[mul_zero,add_zero,L.proj _ hz] at h2
    exact h1.symm.trans h2
  have hDstep(j:ℕ):D j (L.T' (L.T 0+k))=D (j+1) 0:=by
    dsimp[D]
    rw[L.right _ (add_mem (L.maps h0) k)]
    congr 1
    push_cast
    ring
  have hδ(j:ℕ):FullPath 𝔻 (x j) (x (j+1)) (δ j):=
    ⟨(hDc j).comp hγ.1 hγ.2.1,(hDm j).comp hγ.2.1,
      by simp[δ,x,hγ.2.2.1],by simp[δ,x,hγ.2.2.2,hDstep]⟩
  have hx0:x 0=0:=hD0
  let Γ:=capChain 0 δ r
  have hΓ:FullPath 𝔻 0 (x r) Γ:=by
    have H:=actual_cap_chain_full_path x δ (hx0.symm ▸ h0) (fun j _=>hδ j) (n:=r)
    simpa[Γ,hx0] using H
  have hProj':∀j,EqOn ((F∘p)∘δ j) J I₁:=by
    intro j t ht
    change F (p (D j (γ t)))=J t
    rw[hDP j (hγ.2.1 ht),hProj _ ht]
  have hChainEq:∀s,EqOn (capChain a (fun j=>(F∘p)∘δ j) s) (capChain a (fun _=>J) s) I₁:=by
    intro s
    induction s with
    | zero=>intro _ _;rfl
    | succ s ih=>
      intro t ht
      change join (capChain a (fun j=>(F∘p)∘δ j) s) ((F∘p)∘δ s) t=
        join (capChain a (fun _=>J) s) J t
      by_cases he:t≤1/2
      · simp only[ActualB13LandedPathClass.join,if_pos he]
        exact ih ⟨by linarith[ht.1],by linarith⟩
      · simp only[ActualB13LandedPathClass.join,if_neg he]
        exact hProj' s ⟨by linarith,by linarith[ht.2]⟩
  have hEq:∀t∈I₁,F (p (Γ t))=capChain a (fun _=>J) r t:=by
    intro t ht
    change ((F∘p)∘capChain 0 δ r) t=_
    rw[capChain_comp,show (F∘p) 0=a from ha]
    exact hChainEq r ht
  refine ⟨Γ,hΓ,hEq,?_⟩
  rw[hΓ.2.2.2]
  change dd 0 (L.T' (L.T 0+((r:ℤ)*k:ℤ)))≤_
  simpa only[Int.cast_mul,Int.cast_natCast] using actual_based_deck_turn_bound hm hmh L hw hwi hNear ((r:ℤ)*k)

/-- Raw return-gap power q<d is now a uniformly bounded actual
native disk path on the SAME retained phase. -/
theorem actual_value_characteristic_cap_retained_B8_power
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    (V:RetainedB8Tower T hc Hphys m H C)(hm:0<m)
    (n:ℕ){r:ℝ}(hr:0<r)(hr₁:r<1)(q:Fin d):
    let i:Fin (T.p n):=⟨0,T.p_pos n⟩
    let j:Fin (T.q n):=⟨0,by have:2≤T.q n:=(T.qBound n).1;omega⟩
    let a:ℂ:=(T.cell (n+1)).y
    let J:=fun t:ℝ=>capLoop hd c (T.cell (n+1)).A (T.cell (n+1)).B r a (3*t)
    let W:=V.W n i
    ∃k:ℤ,(k=1∨k= -1)∧∃γ:ℝ→ℂ,
      FullPath 𝔻 0 ((W.g j).T' ((W.g j).T 0+((q.val:ℤ)*k:ℤ))) γ∧
      (∀t∈I₁,W.Φ (γ t)=capChain a (fun _=>J) q.val t)∧
      dd 0 (γ 1)≤2*C+π*(d:ℝ)/m:=by
  intro i j a J W
  obtain ⟨k,hk,γ,hγ,hProj,hBound⟩:=actual_value_characteristic_cap_retained_B8_turn V hm n hr hr₁
  obtain ⟨w,hw,hwi,hNear⟩:=W.hNear j
  have ha:W.σ (W.p 0)=a:=by
    have h:=hProj 0 zI
    change W.σ (W.p (γ 0))=J 0 at h
    rw[hγ.2.2.1] at h
    simpa[J,capLoop,completedRay,extendLanding] using h
  obtain ⟨Γ,hΓ,hEq,hC⟩:=actual_repeat_retained_native_cap (W.childEnd j).af (W.g j) (F:=W.σ) hγ hProj ha
    hm (W.hHeight j).1 hw hwi hNear q.val
  refine ⟨k,hk,Γ,hΓ,hEq,hC.trans ?_⟩
  have hkAbs:|(k:ℝ)|=1:=by rcases hk with h|h <;> simp[h]
  rw[abs_mul,abs_of_nonneg (Nat.cast_nonneg q.val : (0:ℝ) ≤ _),hkAbs,mul_one]
  have hq:(q.val:ℝ)≤(d:ℝ):=by exact_mod_cast q.isLt.le
  gcongr

end GeneralMultibrot.ActualNormalizedFilledEnd
