/- Simultaneous normalization of an entire original-plane marked
inverse-sector family and the selected beta-window pair. Actual
global hybrid ray limits determine exactly the same order as in
the normalized model. Adjust only integer representatives,
preserving the true physical sectors and their material. -/
module
public import GeneralMultibrot.ActualDLHybridOrderedRepresentatives
public import GeneralMultibrot.ActualDLMaximalPruning
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex Bornology
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLHybridOrderedRepresentatives
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.ActualDLPhysicalWindowFamilyOrderTransfer
set_option maxHeartbeats 2100000

/-- Shift a true actual sector by an integer while retaining its
physical region and exact both endpoint directions. -/
def shiftSector {d:ℕ}{hd:2≤d}{c:ℂ}(P:RaySector hd c)(n:ℤ):RaySector hd c:=
  ⟨P.x,P.A+n,P.B+n,by linarith[P.AB],by linarith[P.B1],
    landingAngles_add_int P.Al n,landingAngles_add_int P.Bl n⟩

theorem shifted_sector_reg {d:ℕ}{hd:2≤d}{c:ℂ}(P:RaySector hd c)(n:ℤ):
    (shiftSector P n).reg=P.reg:=gapSector_int_shift hd c P.x P.A P.B n

/-- Normalize the source using its actual globally transferred
phases, then retain all material sector identities (including
the true window pair across the anchor cut). -/
theorem actual_transfer_marker_window_order {d D M:ℕ}{hd:2≤d}{c a:ℂ}
    (hc:c∈multibrotSet d)(ha:a∈multibrotSet d)(hM:0<M)(hMD:2*M<D)
    {K:Set ℂ}(hKG:K⊆filledJuliaSet d c)(H:ℂ≃ₜℂ)(hImg:H ''K=filledJuliaSet d a)
    {α:ℂ}(hα:α≠0)(hSlope:Tendsto (fun z:ℂ=>H z/z) (cobounded ℂ) (𝓝 α))
    (P:Fin D→RaySector hd c)(W:RaySector hd c)
    (Q:Fin D→RaySector hd a)(V:RaySector hd a)
    (hQI:Injective (fun i=>(Q i).x))(hQV:∀i,(Q i).x≠V.x)
    (hQO:StrictMono (fun i=>(Q i).A))(hQ1:∀i,(Q i).A<(Q ⟨0,by omega⟩).A+1)
    (hRight:(Q ⟨M,by omega⟩).A<V.B)(hLeft:V.A+1<(Q ⟨D-M,by omega⟩).A)
    (hPL:∀i,Tendsto (fun t=>globalPhi d hd a (H (physicalStrip hd c (t,(P i).A)))) (𝓝[>] 0) (𝓝 (phaseAngle (Q i).A)))
    (hWL:Tendsto (fun t=>globalPhi d hd a (H (physicalStrip hd c (t,W.A)))) (𝓝[>] 0) (𝓝 (phaseAngle V.A)))
    (hWR:Tendsto (fun t=>globalPhi d hd a (H (physicalStrip hd c (t,W.B)))) (𝓝[>] 0) (𝓝 (phaseAngle V.B))):
    ∃P':Fin D→RaySector hd c,∃W':RaySector hd c,
      (∀i,(P' i).x=(P i).x∧(P' i).reg=(P i).reg∧phaseAngle (P' i).A=phaseAngle (P i).A∧phaseAngle (P' i).B=phaseAngle (P i).B)∧
      W'.x=W.x∧W'.reg=W.reg∧phaseAngle W'.A=phaseAngle W.A∧phaseAngle W'.B=phaseAngle W.B∧
      StrictMono (fun i=>(P' i).A)∧(∀i,(P' i).A<(P' ⟨0,by omega⟩).A+1)∧
      (P' ⟨M,by omega⟩).A<W'.B∧W'.A+1<(P' ⟨D-M,by omega⟩).A:=by
  classical
  let i₀:Fin D:=⟨0,by omega⟩
  let i₁:Fin D:=⟨M,by omega⟩
  let i₂:Fin D:=⟨D-M,by omega⟩
  let ι:=Fin D⊕Bool
  let A:ι→ℝ:=Sum.elim (fun i=>(P i).A) (fun b=>if b then W.A else W.B)
  let B:ι→ℝ:=Sum.elim (fun i=>(Q i).A) (fun b=>if b then V.A+1 else V.B)
  let X:ι→ℂ:=Sum.elim (fun i=>(Q i).x) (fun _=>V.x)
  have h0R:(Q i₀).A<V.B:=(hQO (show i₀ < i₁ by exact hM)).trans hRight
  have hL1:V.A+1<(Q i₀).A+1:=hLeft.trans (hQ1 i₂)
  have hWAP:phaseAngle (V.A+1)=phaseAngle V.A:=by simpa only[Int.cast_one] using phaseAngle_add_int V.A (1:ℤ)
  have hLand(j:ι):B j∈landingAngles d hd a (X j):=by
    cases j with
    | inl j=>exact (Q j).Al
    | inr b=>
      cases b
      · exact V.Bl
      · change V.A+1∈landingAngles d hd a V.x
        simpa only[Int.cast_one] using landingAngles_add_int V.Al (1:ℤ)
  have hBI:Injective (fun i=>phaseAngle (B i)):=by
    intro i j he
    change phaseAngle (B i)=phaseAngle (B j) at he
    have hj:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (B i))) (𝓝[>] 0) (𝓝 (X j)):=by rw[he];exact hLand j
    have h:=tendsto_nhds_unique (hLand i) hj
    cases i with
    | inl i=>
      cases j with
      | inl j=>exact congrArg Sum.inl (hQI h)
      | inr b=>exact False.elim (hQV i h)
    | inr b=>
      cases j with
      | inl j=>exact False.elim (hQV j h.symm)
      | inr e=>
        cases b <;> cases e
        · rfl
        · have he':phaseAngle V.B=phaseAngle (V.A+1):=he
          rw[hWAP] at he';exact False.elim (phaseAngle_ne_of_strict_turn V.AB V.B1 he'.symm)
        · have he':phaseAngle (V.A+1)=phaseAngle V.B:=he
          rw[hWAP] at he';exact False.elim (phaseAngle_ne_of_strict_turn V.AB V.B1 he')
        · rfl
  have hLim(j:ι):Tendsto (fun t=>globalPhi d hd a (H (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle (A j)) t)))
    (𝓝[>] 0) (𝓝 (phaseAngle (B j))):=by
    cases j with
    | inl j=>simpa only[A,B,Sum.elim_inl,physicalStrip_eq_angle_ray] using hPL j
    | inr b=>
      cases b
      · change Tendsto (fun t=>globalPhi d hd a (H (rayPt _ c (phaseAngle W.B) t))) (𝓝[>] 0) (𝓝 (phaseAngle V.B))
        simpa only[physicalStrip_eq_angle_ray] using hWR
      · change Tendsto (fun t=>globalPhi d hd a (H (rayPt _ c (phaseAngle W.A) t))) (𝓝[>] 0) (𝓝 (phaseAngle (V.A+1)))
        rw[hWAP];simpa only[physicalStrip_eq_angle_ray] using hWL
  have hAI:Injective (fun i=>phaseAngle (A i)):=by
    intro i j he
    change phaseAngle (A i)=phaseAngle (A j) at he
    apply hBI
    have hh:=hLim i
    rw[he] at hh
    exact tendsto_nhds_unique hh (hLim j)
  have hBturn(j:ι):B j∈Ico (B (Sum.inl i₀)) (B (Sum.inl i₀)+1):=by
    cases j with
    | inl j=>exact ⟨hQO.monotone (show i₀ ≤ j from Nat.zero_le _),hQ1 j⟩
    | inr b=>
      cases b
      · exact ⟨h0R.le,V.B1.trans hL1⟩
      · exact ⟨(h0R.trans V.B1).le,hL1⟩
  obtain ⟨L,hLA,hL0,hLI,hLO⟩:=actual_hybrid_ordered_representatives hd hc ha hKG H.isHomeomorph hImg hα hSlope
    (Sum.inl i₀) A B hAI hBI hBturn hLim
  choose n hn using hLA
  let P':Fin D→RaySector hd c:=fun j=>shiftSector (P j) (n (Sum.inl j))
  have hPA(j:Fin D):(P' j).A=L (Sum.inl j):=(hn (Sum.inl j)).symm
  have hPData(j:Fin D):(P' j).x=(P j).x∧(P' j).reg=(P j).reg∧phaseAngle (P' j).A=phaseAngle (P j).A∧phaseAngle (P' j).B=phaseAngle (P j).B:=
    ⟨rfl,shifted_sector_reg (P j) _,phaseAngle_add_int _ _,phaseAngle_add_int _ _⟩
  have hR:L (Sum.inl i₀)<L (Sum.inr false):=(hLO _ _).2 h0R
  have hLR:L (Sum.inr false)<L (Sum.inr true):=(hLO _ _).2 V.B1
  have hL1':L (Sum.inr true)<L (Sum.inl i₀)+1:=hL0.symm ▸ (hLI _).2
  let l:=L (Sum.inr true)-1
  let r:=L (Sum.inr false)
  have hlr:l<r:=by dsimp[l,r];linarith
  have hr1:r<l+1:=by dsimp[l,r];linarith
  have hl:l=W.A+(n (Sum.inr true)-1:ℤ):=by dsimp[l];rw[hn];change W.A+(n (Sum.inr true):ℝ)-1=W.A+↑(n (Sum.inr true)-1);push_cast;ring
  have hr:r=W.B+(n (Sum.inr false):ℤ):=hn _
  have he:n (Sum.inr false)=n (Sum.inr true)-1:=by
    have h1:(-1:ℝ)<(n (Sum.inr false):ℝ)-(n (Sum.inr true)-1:ℤ):=by linarith[hl,hr,hlr,W.B1]
    have h2:(n (Sum.inr false):ℝ)-(n (Sum.inr true)-1:ℤ)<1:=by linarith[hl,hr,hr1,W.AB]
    have h1':(-1:ℤ)<n (Sum.inr false)-(n (Sum.inr true)-1):=by exact_mod_cast h1
    have h2':n (Sum.inr false)-(n (Sum.inr true)-1)<1:=by exact_mod_cast h2
    omega
  let W':=shiftSector W (n (Sum.inr false))
  have hWA:W'.A=l:=by dsimp[W',shiftSector];rw[he];exact hl.symm
  have hWB:W'.B=r:=hr.symm
  refine ⟨P',W',hPData,rfl,shifted_sector_reg W _,phaseAngle_add_int _ _,phaseAngle_add_int _ _,?_,?_,?_,?_⟩
  · intro i j hij
    change (P' i).A<(P' j).A
    rw[hPA,hPA];exact (hLO _ _).2 (hQO hij)
  · intro j
    rw[hPA,hPA,hL0]
    exact (hLI (Sum.inl j)).2
  · rw[hPA,hWB];exact (hLO _ _).2 hRight
  · rw[hWA,hPA];change L (Sum.inr true)-1+1<L (Sum.inl i₂)
    rw[sub_add_cancel];exact (hLO _ _).2 hLeft

end GeneralMultibrot.ActualDLPhysicalWindowFamilyOrderTransfer
