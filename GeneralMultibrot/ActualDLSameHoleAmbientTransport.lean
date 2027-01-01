/-
Different local and global ambient domains around the SAME
compact petal have a genuine degree-one ordinary-axis mark
transport through physical inclusion, independent of any
external polynomial power-coordinate assumption.
-/
module
public import GeneralMultibrot.ActualJordanRingHeight
public import GeneralMultibrot.ActualLocalInnerEndTransport
public import GeneralMultibrot.ActualDLCommonFreeSide

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualLocalInnerEndTransport
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1100000

theorem actual_same_hole_ambient_transport {X U K:Set ℂ}
    (A:RingCoordinates X K)(B:RingCoordinates U K)(hXU:X⊆U):
    Nonempty (EndTransport A.P B.P id A.h B.h):=by
  apply actual_inner_end_transport_from_local_injectivity A.chart B.chart
    differentiableOn_id (fun z hz=>⟨hXU hz.1,hz.2⟩)
  · intro O hO
    obtain ⟨δ,hδ,hLow⟩:=A.chart.af.low O hO
    exact ⟨δ,hδ,hLow⟩
  · exact ⟨A.h,A.chart.af.h_pos,fun _ _ _ _ h=>h⟩

/-- Exact forward physical mark maps agree modulo an integer when
same real ideal germ is compared in independently chosen charts. -/
theorem actual_same_hole_transport_free_side_mark {X U K T:Set ℂ}
    (A:RingCoordinates X K)(B:RingCoordinates U K)
    (E:EndTransport A.P B.P id A.h B.h)
    (RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    {x:ℝ}(hFree:RB.axisPhase (E.k x)∉closure (B.theta '' (T\K))):
    ∀ᶠ z in 𝓝[S A.h] (x:ℂ),A.P z∉T:=by
  have hL:=actual_reflected_general_phase RB (E.k x)
  have hM:Tendsto E.T (𝓝[S A.h] (x:ℂ)) (𝓝[S B.h] (E.k x:ℂ)):=
    tendsto_nhdsWithin_iff.mpr ⟨E.low x,eventually_mem_nhdsWithin.mono E.m⟩
  have hH:∀ᶠ z in 𝓝[S A.h] (x:ℂ),B.theta (B.P (E.T z))∉closure (B.theta '' (T\K)):=
    (hL.comp hM).eventually (isClosed_closure.isOpen_compl.mem_nhds hFree)
  filter_upwards [hH,self_mem_nhdsWithin] with z hz hzS
  intro hT
  rw [E.c _ hzS] at hz
  exact hz (subset_closure (mem_image_of_mem B.theta ⟨hT,(A.chart.af.maps hzS).2⟩))

/-- The degree-one same-hole inclusion is globally injective on the
literal universal strips, with exactly the physical local domain as
its image. Its inverse has exact ideal limits at every mark. -/
theorem actual_same_hole_transport_inverse {X U K:Set ℂ}
    (A:RingCoordinates X K)(B:RingCoordinates U K)
    (E:EndTransport A.P B.P id A.h B.h):
    InjOn E.T (S A.h)∧
      E.T '' S A.h=S B.h∩B.P ⁻¹'X∧
      ∀x:ℝ,Tendsto (invFunOn E.T (S A.h)) (𝓝[S B.h] (E.k x:ℂ)) (𝓝 (x:ℂ)):=by
  have hTi:InjOn E.T (S A.h):=by
    intro z hz w hw he
    obtain ⟨n,hn⟩:=A.fibers z hz w hw (by
      have h:=congrArg B.P he;rw [E.c _ hz,E.c _ hw] at h;exact h)
    have hN:E.T w=E.T z+n:=by rw [hn,actual_nested_lift_period_int E.per z hz n]
    have hnC:(n:ℂ)=0:=by linear_combination -hN -he
    have hn0:n=0:=by exact_mod_cast hnC
    simpa [hn0] using hn.symm
  refine ⟨hTi,subset_antisymm ?_ ?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨E.m hz,by rw [mem_preimage,E.c _ hz];exact (A.chart.af.maps hz).1⟩
  · intro z hz
    obtain ⟨w,hw,he⟩:=A.chart.af.surj _ ⟨hz.2,(B.chart.af.maps hz.1).2⟩
    obtain ⟨n,hn⟩:=B.fibers _ (E.m hw) z hz.1 (by rw [E.c _ hw];exact he)
    exact ⟨w+n,CanonicalIdeal.add_mem hw n,(actual_nested_lift_period_int E.per w hw n).trans hn.symm⟩
  · intro x
    let J:=invFunOn E.T (S A.h)
    let h:=A.h/2
    have hh:0<h:=half_pos A.chart.af.h_pos
    have hh':h<A.h:=half_lt_self A.chart.af.h_pos
    have hm:lowBox (x-2) (x+2) h⊆S A.h:=fun z hz=>⟨hz.2.1,hz.2.2.trans hh'⟩
    have hFlow:∀ε>0,∃δ>0,∀z∈lowBox (x-2) (x+2) h,z.im<δ→(E.T z).im<ε:=by
      intro ε hε
      have hLow:∀y∈Icc (x-2) (x+2),∀ᶠ z in 𝓝[S A.h] (y:ℂ),E.T z∈{w:ℂ|w.im<ε}:=by
        intro y hy
        exact (E.low y).eventually ((isOpen_lt continuous_im continuous_const).mem_nhds (by simpa using hε))
      obtain ⟨δ,hδ,hD⟩:=actual_uniform_low_rectangle hLow
      exact ⟨δ,hδ,fun z hz hzδ=>hD z (hm hz) ⟨⟨hz.1.1.le,hz.1.2.le⟩,hz.2.1,hzδ⟩⟩
    obtain ⟨r,hr,hrh,G,Gd,Ge,G0,Gneg,Gpos⟩:=actual_horizontal_local_reflection hh
      (show x-2<x-1 by linarith) (show x-1<x+1 by linarith) (show x+1<x+2 by linarith)
      (E.d.mono hm) (fun z hz=>(E.m (hm hz)).1) hFlow
    have hX:x∈Ioo (x-1) (x+1):=⟨by linarith,by linarith⟩
    have hR:r<A.h:=hrh.trans hh'
    have he:=actual_reflected_inverse_side_limit hr hR Gd Ge G0 Gneg Gpos
      (H:=E.T) (J:=J) (k:=B.h)
      (fun z hz=>hTi.leftInvOn_invFunOn ⟨hz.2.1,hz.2.2.trans hR⟩) hX
    have hEq:(E.k x:ℂ)=((G (x:ℂ)).re:ℂ):=tendsto_nhds_unique
      ((E.low x).comp (actual_lower_strip_radial_tendsto A.chart.af.h_pos x))
      (he.1.comp (actual_lower_strip_radial_tendsto A.chart.af.h_pos x))
    rw [hEq]
    exact he.2

end GeneralMultibrot.ActualDLRealAttachment
