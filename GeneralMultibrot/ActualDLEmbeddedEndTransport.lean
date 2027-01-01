/- Genuine degree-one local ordinary transport from an original
physical petal ring into a sewn filled cap. Exact physical
embedding on the local collar, complete cyclic fibers and true
reflected inverse limits; no global projection injectivity. -/
module
public import GeneralMultibrot.ActualDLSameHoleAmbientTransport
public import GeneralMultibrot.ActualDLFreeSideInverseLimit
public import GeneralMultibrot.ActualLocalInnerEndTransport
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualLocalInnerEndTransport
open GeneralMultibrot.ActualDLRealAttachment
namespace GeneralMultibrot.ActualDLEmbeddedEndTransport
set_option maxHeartbeats 1900000

/-- Actual local conformal embedding into an arbitrary global
filled-cap ring. The transported end is literally the embedded
compact hole, and the strip deck degree is one. -/
theorem actual_embedded_local_end_transport {X U K Q:Set ℂ}
    (hX:IsOpen X)(hKX:K⊆X)(A:RingCoordinates X K)(B:RingCoordinates U Q)
    {J:ℂ→ℂ}(hJd:DifferentiableOn ℂ J X)(hJi:InjOn J X)
    (hJK:J ''K=Q)(hJX:J ''X⊆U):Nonempty (EndTransport A.P B.P J A.h B.h):=by
  have hJM:MapsTo J (X\K) (U\Q):=by
    intro z hz;refine ⟨hJX (mem_image_of_mem _ hz.1),?_⟩
    intro h
    obtain ⟨w,hw,he⟩:=hJK.symm ▸ h
    exact hz.2 (hJi (hKX hw) hz.1 he ▸ hw)
  have hEnd:∀O∈𝓝ˢ Q,∃δ>0,∀z∈S A.h,z.im<δ→J (A.P z)∈O:=by
    intro O hO
    let W:=X∩J⁻¹'interior O
    have hWo:IsOpen W:=hJd.continuousOn.isOpen_inter_preimage hX isOpen_interior
    have hKW:K⊆W:=fun z hz=>⟨hKX hz,mem_interior_iff_mem_nhds.mpr
      (mem_nhdsSet_iff_forall.mp hO (J z) (hJK ▸ mem_image_of_mem _ hz))⟩
    obtain ⟨δ,hδ,hL⟩:=A.chart.af.low W (hWo.mem_nhdsSet.mpr hKW)
    exact ⟨δ,hδ,fun z hz hzi=>interior_subset (hL z hz hzi).2⟩
  exact actual_inner_end_transport_from_local_injectivity A.chart B.chart (hJd.mono sdiff_subset) hJM hEnd
    ⟨A.h,A.chart.af.h_pos,hJi.mono (fun z ⟨v,hv,he'⟩=>he' ▸ (A.chart.af.maps hv).1)⟩

/-- True analytic degree-one lift of the embedded local collar:
exact image and genuine two-way ideal inverse limit. This is the
nonidentity sewn-chart form of same-hole ambient transport. -/
theorem actual_embedded_end_transport_inverse {X U K Q:Set ℂ}
    (A:RingCoordinates X K)(B:RingCoordinates U Q){J:ℂ→ℂ}(E:EndTransport A.P B.P J A.h B.h)
    (hJi:InjOn J X)(hK:J ''K=Q)(hKX:K⊆X):
    InjOn E.T (S A.h)∧E.T '' S A.h=S B.h∩B.P ⁻¹'(J ''X)∧
      ∀x:ℝ,Tendsto (invFunOn E.T (S A.h)) (𝓝[S B.h] (E.k x:ℂ)) (𝓝 (x:ℂ)):=by
  have hTi:InjOn E.T (S A.h):=by
    intro z hz w hw he
    obtain ⟨n,hn⟩:=A.fibers z hz w hw (by
      have h:=congrArg B.P he;rw[E.c _ hz,E.c _ hw] at h
      exact hJi (A.chart.af.maps hz).1 (A.chart.af.maps hw).1 h)
    have hN:E.T w=E.T z+n:=by rw[hn,actual_nested_lift_period_int E.per z hz n]
    have hnC:(n:ℂ)=0:=by linear_combination -hN-he
    have hn0:n=0:=by exact_mod_cast hnC
    simpa[hn0] using hn.symm
  refine ⟨hTi,subset_antisymm ?_ ?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨E.m hz,by rw[mem_preimage,E.c _ hz];exact mem_image_of_mem _ (A.chart.af.maps hz).1⟩
  · intro z hz
    obtain ⟨w,hw,hwe⟩:=hz.2
    have hwK:w∉K:=fun h=> (B.chart.af.maps hz.1).2 (hK ▸ (show B.P z∈J ''K from ⟨w,h,hwe⟩))
    obtain ⟨v,hv,he⟩:=A.chart.af.surj _ ⟨hw,hwK⟩
    obtain ⟨n,hn⟩:=B.fibers _ (E.m hv) z hz.1 (by rw[E.c _ hv,he];exact hwe)
    exact ⟨v+n,CanonicalIdeal.add_mem hv n,(actual_nested_lift_period_int E.per v hv n).trans hn.symm⟩
  · intro x
    let I:=invFunOn E.T (S A.h)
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
      (H:=E.T) (J:=I) (k:=B.h)
      (fun z hz=>hTi.leftInvOn_invFunOn ⟨hz.2.1,hz.2.2.trans hR⟩) hX
    have hEq:(E.k x:ℂ)=((G (x:ℂ)).re:ℂ):=tendsto_nhds_unique
      ((E.low x).comp (actual_lower_strip_radial_tendsto A.chart.af.h_pos x))
      (he.1.comp (actual_lower_strip_radial_tendsto A.chart.af.h_pos x))
    rw[hEq];exact he.2

end GeneralMultibrot.ActualDLEmbeddedEndTransport
