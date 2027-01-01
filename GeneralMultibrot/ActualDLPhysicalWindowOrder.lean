/- Whole genuine window and physical inverse-marker family in one
simultaneous positive ordinary order. Distinct actual contacts
imply distinct circular directions; the two window arms are
distinct because material occupies both sides. The selected
window component really contains the zero marker. -/
module
public import GeneralMultibrot.ActualDLOrdinaryGlobalOrder
public import GeneralMultibrot.ActualDLFullInverseMarkerSectors
public import GeneralMultibrot.CanonicalActualRayOrdinarySides
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLBetaAngularWindow
open GeneralMultibrot.ActualDLOrdinaryGlobalOrder GeneralMultibrot.ActualDLAttachmentSectorMarks
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualInverseSectorExact
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ExteriorWinding
namespace GeneralMultibrot.ActualDLPhysicalWindowOrder
set_option maxHeartbeats 3000000

lemma physicalStrip_phase_of_completed {d:ℕ}{hd:2≤d}{c x:ℂ}{θ:ℂ→ℂ}{A:ℝ}{q:ℂ}
    (h:Tendsto (θ∘completedRay hd c A x) (𝓝[>] 0) (𝓝 q)):
    Tendsto (fun t=>θ (physicalStrip hd c (t,A))) (𝓝[>] 0) (𝓝 q):=
  h.congr' ((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin).mono fun t ht=>by
    change 0<t at ht; simp [Function.comp_apply,completedRay,extendLanding,ht])

lemma physical_ray_outside_compact {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {K:Set ℂ}(hKG:K⊆filledJuliaSet d c){A:ℝ}{x:ℂ}
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 x)):
    ∀ t∈Ioc (0:ℝ) 1,completedRay hd c A x t∈Kᶜ:=by
  intro t ht he
  have hG:=greenPotential_zero_of_mem_filled hd (hKG he)
  rw[completedRay_green hd hc hA t ht.1.le] at hG
  exact ht.1.ne' hG

/-- Ordinary side of a true window, with actual labels sorted
jointly with all designated outside sectors, in one turn. -/
theorem actual_physical_window_order {d D M:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    (hM:0<M)(hMD:2*M<D)
    {K:Set ℂ}(hK:IsCompact K)(hKG:K⊆filledJuliaSet d c)
    {φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)
    (P:Fin D→RaySector hd c)(W:RaySector hd c)
    (hPI:Injective (fun i=>(P i).x))(hP:∀i,(P i).x∈K∧Disjoint K (P i).reg∧closure (P i).reg∩K={(P i).x})
    (hPW:∀i,(P i).x≠W.x)(hW:W.x∈K)(hMat:(K∩W.reg).Nonempty∧(K∩W.opp.reg).Nonempty)
    (hAO:StrictMono (fun i=>(P i).A))(hA1:∀i,(P i).A<(P ⟨0,by omega⟩).A+1)
    (hRight:(P ⟨M,by omega⟩).A<W.B)(hLeft:W.A+1<(P ⟨D-M,by omega⟩).A):
    ∃(B:Fin D→ℝ)(l r:ℝ)(S T:Set ℂ),
      StrictMono B∧(∀i,B i<B ⟨0,by omega⟩+1)∧B ⟨M,by omega⟩<r∧r<l∧l<B ⟨D-M,by omega⟩∧
      (∀i,Tendsto (θ∘completedRay hd c (P i).A (P i).x) (𝓝[>] 0) (𝓝 (phaseAngle (B i))))∧
      Disjoint S T∧S∪T=sphere (0:ℂ) 1\{phaseAngle l,phaseAngle r}∧
      (∀J:Set ℂ,J⊆sphere (0:ℂ) 1\{phaseAngle l,phaseAngle r}→IsPreconnected J→J⊆S∨J⊆T)∧
      phaseAngle (B ⟨0,by omega⟩)∈S∧
      (∀q∈S,∀w:ℝ→ℂ,Tendsto w (𝓝[>] 0) (𝓝 q)→
        (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),φ (w t)∈W.reg):=by
  classical
  let i₀:Fin D:=⟨0,by omega⟩
  let i₁:Fin D:=⟨M,by omega⟩
  let i₂:Fin D:=⟨D-M,by omega⟩
  have h0R:(P i₀).A<W.B:=(hAO (show i₀ < i₁ by exact hM)).trans hRight
  have hL1:W.A+1<(P i₀).A+1:=hLeft.trans (hA1 i₂)
  have h0L:W.A<(P i₀).A:=by linarith
  have hMat':(K∩outside hd c W.x W.A W.B).Nonempty:=by
    have he:W.opp.reg=outside hd c W.x W.A W.B:=opposite_sector_eq hd c W.x W.A W.B
    rw[←he];exact hMat.2
  have hWL:Tendsto (fun t=>physicalStrip hd c (t,W.A)) (𝓝[>] 0) (𝓝 W.x):=by simp only[physicalStrip_eq_angle_ray];exact W.Al
  have hWR:Tendsto (fun t=>physicalStrip hd c (t,W.B)) (𝓝[>] 0) (𝓝 W.x):=by simp only[physicalStrip_eq_angle_ray];exact W.Bl
  obtain ⟨qL,qR,S,T,hqL,hqR,hqLR,hLL,hRR,hSc,hTc,hST,hCov,hComp,hS,hT⟩:=
    actual_finer_ray_marking_full hd hc W.AB W.B1 hWL hWR E hK hKG hW hMat.1 hMat'
  choose p hpN hpLow hpA hpB hpCov using fun i:Fin D=>actual_outside_sector_ordinary_mark hc hK hKG E (P i)
    (hP i).1 (hP i).2.1 (hP i).2.2
  let ι:=Fin D⊕Bool
  let A:ι→ℝ:=Sum.elim (fun i=>(P i).A) (fun b=>if b then W.A+1 else W.B)
  let X:ι→ℂ:=Sum.elim (fun i=>(P i).x) (fun _=>W.x)
  let Q:ι→ℂ:=Sum.elim p (fun b=>if b then qL else qR)
  have hX(i:ι):X i∈K:=by cases i with | inl j=>exact (hP j).1 | inr _=>exact hW
  have hN(i:ι):‖Q i‖=1:=by cases i with | inl j=>exact hpN j | inr b=>cases b <;> assumption
  have hLand(i:ι):A i∈landingAngles d hd c (X i):=by
    cases i with
    | inl j=>exact (P j).Al
    | inr b=>
      cases b
      · exact W.Bl
      · simpa only[A,X,Sum.elim_inr,if_true,Int.cast_one] using landingAngles_add_int W.Al (1:ℤ)
  have hLC(i:ι):Tendsto (θ∘completedRay hd c (A i) (X i)) (𝓝[>] 0) (𝓝 (Q i)):=by
    cases i with
    | inl j=>exact hpA j
    | inr b=>
      cases b
      · exact hRR
      · have hE:∀ᶠ t in 𝓝[>] (0:ℝ),
            θ (completedRay hd c W.A W.x t)=θ (completedRay hd c (W.A+1) W.x t):=by
          filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with t ht
          change 0<t at ht
          rw[completedRay,completedRay,extendLanding,extendLanding,if_pos ht,if_pos ht]
          congr 1
          exact (physicalStrip_fibers hd hc (q:=(t,W.A)) (q':=(t,W.A+1)) ht ht).2 ⟨rfl,1,by simp⟩
        exact hLL.congr' hE
  have hALim(i:ι):Tendsto (fun t=>physicalStrip hd c (t,A i)) (𝓝[>] 0) (𝓝 (X i)):=by
    simp only[physicalStrip_eq_angle_ray];exact hLand i
  have hQX(i j:ι)(he:Q i=Q j):X i=X j:=by
    by_contra hn
    exact actual_landed_arcs_distinct_direction E (completedRay_continuous hd hc (hALim i))
      (completedRay_continuous hd hc (hALim j)) (physical_ray_outside_compact hc hKG (hALim i))
      (physical_ray_outside_compact hc hKG (hALim j)) (hN i) (hN j) (hLC i) (hLC j)
      (by simpa[completedRay,extendLanding] using hn) hK he
  have hQI:Injective Q:=by
    intro i j he
    have h:=hQX i j he
    cases i with
    | inl i=>
      cases j with
      | inl j=>exact congrArg Sum.inl (hPI h)
      | inr b=>exact False.elim (hPW i h)
    | inr b=>
      cases j with
      | inl j=>exact False.elim (hPW j h.symm)
      | inr e=>
        cases b <;> cases e
        · rfl
        · exact False.elim (hqLR he.symm)
        · exact False.elim (hqLR he)
        · rfl
  have hAI:Injective (fun i=>phaseAngle (A i)):=by
    intro i j he
    change phaseAngle (A i)=phaseAngle (A j) at he
    have hji:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle (A i))) (𝓝[>] 0) (𝓝 (X j)):=by rw[he];exact hLand j
    have hLim:=tendsto_nhds_unique (hLand i) hji
    cases i with
    | inl i=>
      cases j with
      | inl j=>exact congrArg Sum.inl (hPI hLim)
      | inr b=>exact False.elim (hPW i hLim)
    | inr b=>
      cases j with
      | inl j=>exact False.elim (hPW j hLim.symm)
      | inr e=>
        cases b <;> cases e
        · rfl
        · have hEq:phaseAngle W.B=phaseAngle (W.A+1):=he
          have hTurn:=phaseAngle_add_int W.A (1:ℤ)
          simp only[Int.cast_one] at hTurn
          rw[hTurn] at hEq
          exact False.elim (phaseAngle_ne_of_strict_turn W.AB W.B1 hEq.symm)
        · have hEq:phaseAngle (W.A+1)=phaseAngle W.B:=he
          have hTurn:=phaseAngle_add_int W.A (1:ℤ)
          simp only[Int.cast_one] at hTurn
          rw[hTurn] at hEq
          exact False.elim (phaseAngle_ne_of_strict_turn W.AB W.B1 hEq)
        · rfl
  obtain ⟨L,hLP,hLO⟩:=actual_ordinary_global_circular_labels hd hc E hK hKG A Q hAI hQI hN
    (fun i=>by simpa only[physicalStrip_eq_angle_ray] using physicalStrip_phase_of_completed (hLC i))
  let B:Fin D→ℝ:=fun i=>L (Sum.inl i)
  let l:=L (Sum.inr true)
  let r:=L (Sum.inr false)
  have hBm:StrictMono B:=by
    intro i j hij
    have hi : i₀ ≤ i := Nat.zero_le _
    exact (hLO (Sum.inl i) (Sum.inl j) (hAO hij)
      (by change (P j).A<(P i).A+1;linarith[hA1 j,hAO.monotone hi])).1
  have hB1(i:Fin D):B i<B i₀+1:=by
    by_cases he:i=i₀
    · rw[he];linarith
    · have hi : i₀ < i := lt_of_le_of_ne (Nat.zero_le _) (Ne.symm he)
      exact (hLO (Sum.inl i₀) (Sum.inl i) (hAO hi) (hA1 i)).2
  have hBR:B i₁<r:=(hLO (Sum.inl i₁) (Sum.inr false) hRight (by
    change W.B<(P i₁).A+1
    have hi : i₀ ≤ i₁ := Nat.zero_le _
    linarith[W.B1,hL1,hAO.monotone hi])).1
  have hRL:r<l:=(hLO (Sum.inr false) (Sum.inr true) W.B1 (by change W.A+1<W.B+1;linarith[W.AB])).1
  have hLB:l<B i₂:=(hLO (Sum.inr true) (Sum.inl i₂) hLeft (by
    change (P i₂).A<W.A+1+1
    have h21:=hA1 i₂
    have h00:(P i₀).A<W.A+1:=h0R.trans W.B1
    linarith)).1
  have hRay0:∀ᶠ t in 𝓝[>] (0:ℝ),completedRay hd c (P i₀).A (P i₀).x t∈W.reg:=by
    have hSamp:physicalStrip hd c (1,(P i₀).A)∈W.reg:=
      (exterior_mem_sector_iff hd hc W.AB W.B1 hWL hWR
        (show 0<greenPotential d c (physicalStrip hd c (1,(P i₀).A)) by rw[physicalStrip_green hd hc one_pos];norm_num)).2
        ⟨(1,(P i₀).A),⟨one_pos,h0L,h0R⟩,rfl⟩
    have hWhole:=actual_distinct_ray_whole_in_sector hd hc (hPW i₀).symm W.Al W.Bl (P i₀).Al
      ⟨physicalStrip hd c (1,(P i₀).A),⟨1,by norm_num,by simp[completedRay,extendLanding]⟩,hSamp⟩
    exact (show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin).mono
      (fun t ht=>hWhole ⟨t,ht.le,rfl⟩)
  have hp0S:p i₀∈S:=by
    have hu:p i₀∈sphere (0:ℂ) 1\{qL,qR}:=by
      refine ⟨mem_sphere_zero_iff_norm.2 (hpN i₀),?_⟩
      rintro (he|he)
      · have hh:(Sum.inl i₀:ι)=Sum.inr true:=hQI (show Q (Sum.inl i₀)=Q (Sum.inr true) from he)
        cases hh
      · have hh:(Sum.inl i₀:ι)=Sum.inr false:=hQI (show Q (Sum.inl i₀)=Q (Sum.inr false) from he)
        cases hh
    rcases hCov.symm ▸ hu with h|h
    · exact h
    · have hOut:∀ᶠ t in 𝓝[>] (0:ℝ),completedRay hd c (P i₀).A (P i₀).x t∈Kᶜ:=
        (show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 1 from Ioo_mem_nhdsGT one_pos).mono fun t ht=>physical_ray_outside_compact hc hKG (hALim (Sum.inl i₀)) t ⟨ht.1,ht.2.le⟩
      have hExt:∀ᶠ t in 𝓝[>] (0:ℝ),(θ∘completedRay hd c (P i₀).A (P i₀).x) t∈exterior:=
        hOut.mono fun t ht=>E.theta_maps ht
      have hO:=hT (p i₀) h _ (hpA i₀) hExt
      obtain ⟨t,⟨htR,htO⟩,htOut⟩:=((hRay0.and hO).and hOut).exists
      have htO':completedRay hd c (P i₀).A (P i₀).x t∈W.opp.reg:=by
        have h:=htO
        change φ (θ (completedRay hd c (P i₀).A (P i₀).x t))∈outside hd c W.x W.A W.B at h
        rw[E.right _ htOut] at h
        have he:W.opp.reg=outside hd c W.x W.A W.B:=opposite_sector_eq hd c W.x W.A W.B
        rwa[←he] at h
      exact False.elim ((show completedRay hd c (P i₀).A (P i₀).x t∈(closure W.reg)ᶜ from W.opp_eq hc ▸ htO') (subset_closure htR))
  have hLq:phaseAngle l=qL:=hLP (Sum.inr true)
  have hRq:phaseAngle r=qR:=hLP (Sum.inr false)
  refine ⟨B,l,r,S,T,hBm,hB1,hBR,hRL,hLB,?_,hST,?_,?_,?_,?_⟩
  · intro i;rw[show phaseAngle (B i)=p i from hLP (Sum.inl i)];exact hpA i
  · rw[hLq,hRq];exact hCov
  · rw[hLq,hRq];exact hComp
  · rw[show phaseAngle (B i₀)=p i₀ from hLP (Sum.inl i₀)];exact hp0S
  · exact hS

end GeneralMultibrot.ActualDLPhysicalWindowOrder
