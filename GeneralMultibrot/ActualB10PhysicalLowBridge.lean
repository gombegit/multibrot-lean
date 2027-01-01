/- A true path in the selected normalized bush, with prescribed
endpoints and bounded class in its PHYSICAL lower collar minus every
ordinary child collar. The old projection is the same filled chart;
the uniform geometry used is precisely original ring compatibility
and actual child exterior marks. -/
module
public import GeneralMultibrot.ActualB10PathPushBundle
public import GeneralMultibrot.ActualB10OwnRingTransfer
public import GeneralMultibrot.ActualB10AwayActualChildren
public import GeneralMultibrot.ActualOrdinaryExteriorMonotone
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualReturnDiskNormalForm
namespace GeneralMultibrot.ActualB10BoundedPathClass
set_option maxHeartbeats 3500000
local notation "𝔻"=>ball (0:ℂ) 1

def PhysicalLowPiece {ι:Type*}(K:Set ℂ)(P:ℂ→ℂ)(t:ℝ)
    (J:ι→Set ℂ)(θ:ι→ℂ→ℂ)(r:ℝ):Set ℂ:=
  Lower K P t\⋃j,roundInside (J j) (θ j) r

theorem actual_marked_bush_low_bridge {Kappa H t Ls:ℝ}(hKappa:0<Kappa)(ht:0<t)
    (hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls)
    {r a₄:ℝ}(hr:1<r)(ha₄:1<a₄)(Cref C:ℝ):
    ∃a Lb:ℝ,1<a∧0≤Lb∧∀{ι:Type*}{Y K Ω:Set ℂ}
      (A:FilledEnd Y K){b:ℂ}(D:DiskCoordinates A.D b)
      (R:RingCoordinates 𝔻 (D.ψ '' A.C))(hR:R.h=A.h)
      (hRing:∀z∈S R.h,A.Q (D.φ (R.P z))=A.P z)
      (hCap:(A.Q∘D.φ) '' (D.ψ '' A.C)=K)
      (hY:Y⊆Kᶜ)(hFib:∀z∈S (A.h/2),∀w∈S (A.h/2),A.P z=A.P w→∃n:ℤ,w=z+n)
      (hSmall:t<A.h/2)(hH:R.h≤H)
      (hX:IsCompact (D.ψ '' A.C))(hXn:(D.ψ '' A.C).Nonempty)
      (hXD:D.ψ '' A.C⊆𝔻)(hXdiam:1/Kappa≤Metric.diam (D.ψ '' A.C))
      {p:ℂ→ℂ}(hp:Ecv (D.ψ '' A.C) Ω p R)
      (J:ι→Set ℂ)(hJK:∀j,J j⊆K)(hJc:∀j,IsCompact (J j))
      {φ θ:ι→ℂ→ℂ}(E:∀j,ExteriorPair (J j) (φ j) (θ j))
      (hParentLow:roundInside K A.θ a₄⊆Lower K A.P (t/8))
      (Φ:ℂ→ℂ)(hΦ:Φ=A.Q∘D.φ∘p)
      (hAvoid:∀j,MapsTo Φ 𝔻 (J j)ᶜ)
      (hMid:∀j,∃u:ℂ,‖u‖<1∧dd 0 u≤Cref∧‖θ j (Φ u)‖=r),
      ∀O:Set ℂ,PhysicalLowPiece K A.P t J θ a⊆O→
      ∀x x':ℂ,‖x‖<1→‖x'‖<1→dd 0 x≤C→dd 0 x'≤C→
        p x∈Lower (D.ψ '' A.C) R.P (A.h/2)→
        p x'∈Lower (D.ψ '' A.C) R.P (A.h/2)→
        Φ x∈Lower K A.P (t/2)→Φ x'∈Lower K A.P (t/2)→
        Br Φ O Lb x x':=by
  obtain ⟨a₃,ha₃,hAway⟩:=actual_bounded_marked_points_away_children hr Cref (C+1)
  let a:=min a₃ a₄
  obtain ⟨Lb,hLb,hPush⟩:=actual_ring_push_bridge hKappa ht C hLs0 hLs (Cx:=H)
  refine ⟨a,Lb,lt_min ha₃ ha₄,hLb,?_⟩
  intro ι Y K Ω A b D R hR hRing hCap hY hFib hSmall hH hX hXn hXD hXdiam
    p hp J hJK hJc φ θ E hParentLow Φ hΦ hAvoid hMid O hSub x x' hx hx' hc hc' hOn hOn' hP hP'
  let X:=D.ψ '' A.C
  let σ:=A.Q∘D.φ
  have hProj:Φ=σ∘p:=hΦ
  have hSigD:DifferentiableOn ℂ σ 𝔻:=A.Qdiff.comp D.φd D.φb.mapsTo
  have hΦd:DifferentiableOn ℂ Φ 𝔻:=by
    rw[hProj]
    exact hSigD.comp hp.univ.diff (fun z hz=>hp.sub (hp.univ.maps hz))
  obtain ⟨hImgs,hInj,hTransfer⟩:=actual_own_ring_projection_transfer A D R hR hRing hCap hY hFib
  have htH:t<R.h:=by rw[hR];linarith [A.U.af.h_pos]
  have hLx:p x∈Lower X R.P (t/2):=(hTransfer (by linarith [A.U.af.h_pos]) _ hOn).1
    (by change (σ∘p) x∈_;rw[←hProj];exact hP)
  have hLx':p x'∈Lower X R.P (t/2):=(hTransfer (by linarith [A.U.af.h_pos]) _ hOn').1
    (by change (σ∘p) x'∈_;rw[←hProj];exact hP')
  have hCond:∀z:ℂ,‖z‖<1→p z∈Lower X R.P t→
      (dd 0 z≤C+1∨∃u∈S R.h,t/8≤u.im∧p z=R.P u)→
      Φ z∈PhysicalLowPiece K A.P t J θ a:=by
    intro z hz hzL hzCase
    have hzPhys:Φ z∈Lower K A.P t:=by
      rw[hProj,←hImgs _ (by linarith [A.U.af.h_pos])]
      exact mem_image_of_mem σ hzL
    refine ⟨hzPhys,?_⟩
    intro hzBad
    obtain ⟨j,hj⟩:=mem_iUnion.1 hzBad
    rcases hzCase with hBound|⟨u,hu,huHigh,hpu⟩
    · obtain ⟨v,hv,hvC,hvR⟩:=hMid j
      have hOff:=hAway (E j) hΦd (hAvoid j) hv hvC hvR _ hz hBound
      exact hOff (by
        rcases hj with hj|hj
        · exact Or.inl hj
        · exact Or.inr ⟨hj.1,hj.2.trans_le (min_le_left _ _)⟩)
    · have hj':Φ z∈roundInside (J j) (θ j) a₄:=by
        rcases hj with hj|hj
        · exact Or.inl hj
        · exact Or.inr ⟨hj.1,hj.2.trans_le (min_le_right _ _)⟩
      have hSmall':Φ z∈Lower K A.P (t/8):=
        hParentLow (actual_round_inside_mono (hJc j) (hJK j) (E j) A.ext hj')
      have hPz:p z∈Lower X R.P (t/8):=
        (hTransfer (by linarith [A.U.af.h_pos]) _ (Lower.mono hSmall.le hzL)).1 (by
          change (σ∘p) z∈Lower K A.P (t/8);rw[←hProj];exact hSmall')
      rw[hpu] at hPz
      rcases hPz with hPz|⟨v,hv,hev⟩
      · exact (R.chart.af.maps hu).2 hPz
      · obtain ⟨n,hn⟩:=R.fibers v (S_mono (by linarith) hv) u hu hev
        have hIm:u.im=v.im:=by rw[hn];simp
        linarith [hv.2]
  exact hPush X Ω p R hX hXn hXD hp hH htH hXdiam Φ O hΦd
    (fun z hz hzL h=>hSub (hCond z hz hzL h)) x x' hx hx' hc hc' hLx hLx'

end GeneralMultibrot.ActualB10BoundedPathClass
