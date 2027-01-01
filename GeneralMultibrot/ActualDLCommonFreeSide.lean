/-
DL5 true common free side of nested compact obstacles. The original
old ordinary arc has a full, strictly increasing lifted coordinate
in the new annulus. Local reflection is proved from physical collar
clearance and actual heights; no global boundary LC is asserted.
-/
module
public import GeneralMultibrot.ActualDLNestedRingLift
public import GeneralMultibrot.ActualDLFreeSideInverseLimit
public import GeneralMultibrot.CanonicalActualMarkedSectorRectangle

@[expose] public section
open Set Filter Topology Function Complex Metric
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S inv_holo)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualAnnularHeightCoordinate
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1900000

/-- A true physical free ordinary side supplies a whole positive
strip collar free of the added compact obstacle, over every
compact subinterval of that side. -/
theorem actual_nested_free_low_box {U K T:Set ℂ}(A:RingCoordinates U K)
    (R:ReflectedOrdinaryEnd A.theta A.P A.h)
    {u v a b:ℝ}(hua:u<a)(hab:a<b)(hbv:b<v)
    (hFree:∀x∈Ioo u v,R.axisPhase x∉closure (A.theta '' (T\K))):
    ∃ r>0,r<A.h ∧ lowBox a b r⊆S A.h∩(A.P ⁻¹'T)ᶜ:=by
  have hLow:∀x∈Icc a b,∀ᶠ z in 𝓝[S A.h] (x:ℂ),A.P z∈Tᶜ:=by
    intro x hx
    have hF:=hFree x ⟨hua.trans_le hx.1,hx.2.trans_lt hbv⟩
    filter_upwards [(actual_reflected_general_phase R x).eventually (isClosed_closure.isOpen_compl.mem_nhds hF),
      self_mem_nhdsWithin] with z hz hzS
    intro hT
    exact hz (subset_closure ⟨A.P z,⟨hT,(A.chart.af.maps hzS).2⟩,rfl⟩)
  obtain ⟨τ,hτ,hτL⟩:=actual_uniform_low_rectangle (D:=Tᶜ) hLow
  let r:=min τ A.h/2
  have hr:0<r:=half_pos (lt_min hτ A.chart.af.h_pos)
  have hrh:r<A.h:=(half_lt_self (lt_min hτ A.chart.af.h_pos)).trans_le (min_le_right _ _)
  have hrτ:r<τ:=(half_lt_self (lt_min hτ A.chart.af.h_pos)).trans_le (min_le_left _ _)
  exact ⟨r,hr,hrh,fun z hz=>⟨⟨hz.2.1,hz.2.2.trans hrh⟩,
    hτL z ⟨hz.2.1,hz.2.2.trans hrh⟩ ⟨⟨hz.1.1.le,hz.1.2.le⟩,hz.2.1,hz.2.2.trans hrτ⟩⟩⟩

/-- Common free-side transition of the exact analytically lifted
inclusion, with genuine inverse from the larger compact obstacle.
The real lift is strictly increasing even at inaccessible
physical boundary points: all limits are ideal-axis limits. -/
theorem actual_nested_free_side_transition {U K T:Set ℂ}
    (hU:IsOpen U)(hT:IsCompact T)(hTU:T⊆U)(hKT:K⊆T)
    (A:RingCoordinates U K)(B:RingCoordinates U T)
    (R:ReflectedOrdinaryEnd A.theta A.P A.h)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))(Ji:InjOn J (S B.h))
    (Je:∀z∈S B.h,A.P (J z)=B.P z)
    (JImage:J '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ)
    {u v:ℝ}(huv:u<v)
    (hFree:∀x∈Ioo u v,R.axisPhase x∉closure (A.theta '' (T\K))):
    ∃ b:ℝ→ℝ,ContinuousOn b (Ioo u v)∧StrictMonoOn b (Ioo u v)∧
      ∀x∈Ioo u v,Tendsto (invFunOn J (S B.h)) (𝓝[S A.h] (x:ℂ)) (𝓝 (b x:ℂ))∧
        Tendsto J (𝓝[S B.h] (b x:ℂ)) (𝓝 (x:ℂ)):=by
  let W:=J '' S B.h
  let H:=invFunOn J (S B.h)
  obtain ⟨hH,Hd⟩:=inv_holo (isOpen_S _) Jd Ji
  obtain ⟨q,qc,qT,_,_,qEq,_⟩:=actual_canonical_ring_height_function hU hT hTU B
  have hHd:∀ε>0,∃δ>0,∀z∈W,z.im<δ→(H z).im<ε:=by
    intro ε hε
    let O:={p:ℂ|q p<ε/B.h}
    have hOo:IsOpen O:=isOpen_lt qc continuous_const
    have hKO:K⊆O:=fun p hp=>by change q p<ε/B.h;rw [qT _ (hKT hp)];exact div_pos hε B.chart.af.h_pos
    obtain ⟨δ,hδ,hδO⟩:=A.chart.af.low O (hOo.mem_nhdsSet.mpr hKO)
    refine ⟨δ,hδ,fun z hz hzδ=>?_⟩
    have hzS:z∈S A.h:=(show z∈S A.h∩(A.P ⁻¹'T)ᶜ from JImage ▸ hz).1
    have hp:=hδO z hzS hzδ
    change q (A.P z)<ε/B.h at hp
    have hEq:A.P z=B.P (H z):=by rw [←Je _ (hH z hz).1,(hH z hz).2]
    rw [hEq,qEq _ (hH z hz).1] at hp
    exact (div_lt_div_iff_of_pos_right B.chart.af.h_pos).mp hp
  have hLocal:∀x∈Ioo u v,∃c d r:ℝ,c<x∧x<d∧u<c∧d<v∧0<r∧r<A.h∧
      ∃E:ℂ→ℂ,DifferentiableOn ℂ E (reflBox c d r)∧
      EqOn E H (lowBox c d r)∧(∀y∈Ioo c d,(E (y:ℂ)).im=0)∧
      (∀z∈reflBox c d r,z.im<0→(E z).im<0)∧
      (∀z∈reflBox c d r,0<z.im→0<(E z).im)∧
      (∀z∈lowBox c d r,J (H z)=z):=by
    intro x hx
    let a:ℝ:=(u+x)/2
    let b:ℝ:=(x+v)/2
    let c:ℝ:=(a+x)/2
    let d:ℝ:=(x+b)/2
    have hua:u<a:=by dsimp [a];linarith [hx.1]
    have hax:a<x:=by dsimp [a];linarith [hx.1]
    have hxb:x<b:=by dsimp [b];linarith [hx.2]
    have hbv:b<v:=by dsimp [b];linarith [hx.2]
    have hac:a<c:=by dsimp [c];linarith
    have hcx:c<x:=by dsimp [c];linarith
    have hxd:x<d:=by dsimp [d];linarith
    have hdb:d<b:=by dsimp [d];linarith
    obtain ⟨s,hs,hsh,hBox⟩:=actual_nested_free_low_box A R hua (hax.trans hxb) hbv hFree
    have hBW:lowBox a b s⊆W:=by change lowBox a b s⊆J '' S B.h;rw [JImage];exact hBox
    obtain ⟨r,hr,hrs,E,Ed,Ee,E0,En,Ep⟩:=actual_horizontal_local_reflection
      hs hac (hcx.trans hxd) hdb (Hd.mono hBW)
      (fun z hz=>(hH z (hBW hz)).1.1)
      (fun ε hε=>by
        obtain ⟨δ,hδ,hL⟩:=hHd ε hε
        exact ⟨δ,hδ,fun z hz hzδ=>hL z (hBW hz) hzδ⟩)
    refine ⟨c,d,r,hcx,hxd,hua.trans hac,hdb.trans hbv,hr,hrs.trans hsh,E,Ed,Ee,E0,En,Ep,?_⟩
    intro z hz
    exact (hH z (hBW ⟨⟨hac.trans hz.1.1,hz.1.2.trans hdb⟩,hz.2.1,hz.2.2.trans hrs⟩)).2
  have hLim:∀x∈Ioo u v,∃ y:ℝ,Tendsto H (𝓝[S A.h] (x:ℂ)) (𝓝 (y:ℂ))∧
    Tendsto J (𝓝[S B.h] (y:ℂ)) (𝓝 (x:ℂ)):=by
    intro x hx
    obtain ⟨c,d,r,hcx,hxd,_,_,hr,hrh,E,Ed,Ee,E0,En,Ep,Hj⟩:=hLocal x hx
    exact ⟨_,actual_reflected_inverse_side_limit hr hrh Ed Ee E0 En Ep Hj ⟨hcx,hxd⟩⟩
  classical
  let b:ℝ→ℝ:=fun x=>if hx:x∈Ioo u v then (hLim x hx).choose else 0
  have hbL:∀x∈Ioo u v,Tendsto H (𝓝[S A.h] (x:ℂ)) (𝓝 (b x:ℂ))∧
    Tendsto J (𝓝[S B.h] (b x:ℂ)) (𝓝 (x:ℂ)):=by
    intro x hx
    rw [show b x=(hLim x hx).choose from dif_pos hx]
    exact (hLim x hx).choose_spec
  have hDer:∀x∈Ioo u v,∃D:ℝ,0≤D∧HasDerivAt b D x:=by
    intro x hx
    obtain ⟨c,d,r,hcx,hxd,huc,hdv,hr,hrh,E,Ed,Ee,E0,En,Ep,Hj⟩:=hLocal x hx
    have hEq:∀y∈Ioo c d,b y=(E (y:ℂ)).re:=by
      intro y hy
      have hyUV:y∈Ioo u v:=⟨huc.trans hy.1,hy.2.trans hdv⟩
      have L₁:=(hbL y hyUV).1.comp (actual_lower_strip_radial_tendsto A.chart.af.h_pos y)
      have L₂:=(actual_reflected_inverse_side_limit (k:=B.h) hr hrh Ed Ee E0 En Ep Hj hy).1.comp
        (actual_lower_strip_radial_tendsto A.chart.af.h_pos y)
      exact ofReal_injective (tendsto_nhds_unique L₁ L₂)
    obtain ⟨D,hD,hDE⟩:=actual_horizontal_axis_derivative hr Ed E0 Ep ⟨hcx,hxd⟩
    exact ⟨D,hD,hDE.congr_of_eventuallyEq (by filter_upwards [Ioo_mem_nhds hcx hxd] with y hy using hEq y hy)⟩
  have hc:ContinuousOn b (Ioo u v):=fun x hx=>(hDer x hx).choose_spec.2.continuousAt.continuousWithinAt
  have hm:MonotoneOn b (Ioo u v):=monotoneOn_of_deriv_nonneg (convex_Ioo _ _) hc
    (fun x hx=>(hDer x (interior_subset hx)).choose_spec.2.differentiableAt.differentiableWithinAt)
    (fun x hx=>by obtain ⟨D,hD,hDb⟩:=hDer x (interior_subset hx);rw [hDb.deriv];exact hD)
  have hStrict:StrictMonoOn b (Ioo u v):=by
    intro x hx y hy hxy
    apply lt_of_le_of_ne (hm hx hy hxy.le)
    intro he
    have L₁:=(hbL x hx).2.comp (actual_lower_strip_radial_tendsto B.chart.af.h_pos (b x))
    have L₂:=(hbL y hy).2.comp (actual_lower_strip_radial_tendsto B.chart.af.h_pos (b y))
    rw [←he] at L₂
    exact hxy.ne (ofReal_injective (tendsto_nhds_unique L₁ L₂))
  exact ⟨b,hc,hStrict,hbL⟩

end GeneralMultibrot.ActualDLRealAttachment
