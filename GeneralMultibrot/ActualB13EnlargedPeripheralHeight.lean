/-  Inclusion comparison for an enlarged compact end with true
same-petal host. The enlarged hole need not equal the old hole,
and the source low end need not approach the old hole. A genuine
single-hole host identifies the peripheral deck, then the exact
same lift extends to the complete source strip. Nonzero winding
guarantees a nonzero integer, not inferred from finite-sheet data. -/
module
public import GeneralMultibrot.ActualDLCriticalOrdinaryCover
public import GeneralMultibrot.ActualLocalInnerEndTransport
public import GeneralMultibrot.ActualFunnelHorizontalWinding
public import GeneralMultibrot.ActualOuterDiskHeight
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.ExteriorWinding
open GeneralMultibrot.ActualDLCriticalOrdinaryCover GeneralMultibrot.ActualLocalInnerEndTransport
open GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.CanonicalStripAutomorphism
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 6000000

theorem actual_enlarged_compact_peripheral_height_le
    {K₀ K O Y₀ Y:Set ℂ}{φ₀ θ₀ φ θ P Q:ℂ→ℂ}{h k:ℝ}
    (hKO:K₀⊆O)(hKK:K⊆K₀)
    (hOo:IsOpen O)(hOs:IsSimplyConnected O)(hOb:Bornology.IsBounded O)
    (hKc:IsCompact K)(hKn:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKnt:K.Nontrivial)
    (hY₀:Y₀⊆K₀ᶜ)(hY:Y⊆Kᶜ)(hInc:Y₀⊆Y)(hHost:O\K⊆Y)
    (E₀:ExteriorPair K₀ φ₀ θ₀)(E:ExteriorPair K φ θ)
    (A:UniversalEnd Y₀ (𝓝ˢ K₀) θ₀ P h)(B:UniversalEnd Y (𝓝ˢ K) θ Q k):h≤k:=by
  classical
  obtain ⟨R,g,C,hFib⟩:=actual_complete_one_hole_end E hOo hOs hOb hKc hKn hKf hKnt (hKK.trans hKO)
  have hCinc:MapsTo (id:ℂ→ℂ) (O\K) Y:=hHost
  obtain ⟨D⟩:=actual_inner_end_transport_from_local_injectivity C B differentiableOn_id hCinc
    (by simpa only[id_eq] using C.af.low) ⟨1,one_pos,fun _ _ _ _ he=>he⟩
  obtain ⟨δ,hδ,hSmall⟩:=A.af.low O (hOo.mem_nhdsSet.mpr hKO)
  let r:=min δ h/2
  have hr:0<r:=half_pos (lt_min hδ A.af.h_pos)
  have hrδ:r<δ:=(half_lt_self (lt_min hδ A.af.h_pos)).trans_le (min_le_left _ _)
  have hrh:r<h:=(half_lt_self (lt_min hδ A.af.h_pos)).trans_le (min_le_right _ _)
  have hs:S r⊆S h:=fun z hz=>⟨hz.1,hz.2.trans hrh⟩
  have hP:MapsTo P (S r) (O\K):=fun z hz=>
    ⟨hSmall z (hs hz) (hz.2.trans hrδ),fun he=>hY₀ (A.af.maps (hs hz)) (hKK he)⟩
  let z₀:ℂ:=(r/2:ℝ)*I
  have hz₀:z₀∈S r:=by simp[z₀,S,hr]
  obtain ⟨a,ha,haP⟩:=C.af.surj _ (hP hz₀)
  obtain ⟨L,Ld,Lm,Le,L0⟩:=C.af.lift (S r) (isOpen_S r) (convex_S r) P
    (A.af.diff.mono hs) hP z₀ hz₀ a ha haP
  have hShiftR:MapsTo (fun z:ℂ=>z+1) (S r) (S r):=fun z hz=>by simpa[S] using hz
  have hEq:R (L z₀)=R (L (z₀+1)):=by
    rw[Le _ hz₀,Le _ (hShiftR hz₀),A.af.period _ (hs hz₀)]
  obtain ⟨m,hm⟩:=hFib _ (Lm hz₀) _ (Lm (hShiftR hz₀)) hEq
  have hLp:∀z∈S r,L (z+1)=L z+m:=
    C.af.uniq (convex_S r).isPreconnected (Ld.continuousOn.comp (by fun_prop) hShiftR)
      (Ld.continuousOn.add continuousOn_const) (Lm.comp hShiftR)
      (fun z hz=>by rw[Le _ (hShiftR hz),C.af.per (Lm hz) m,Le _ hz,A.af.period _ (hs hz)])
      hz₀ hm
  have hm0:m≠0:=by
    intro hmz
    obtain ⟨x,hx⟩:=hKnt.nonempty
    have hx₀:x∈K₀:=hKK hx
    have hw:=actual_horizontal_end_winding_nonzero hY₀ E₀ A (half_pos hr) ((half_lt_self hr).trans hrh) hx₀
    obtain ⟨l,ld,le,lp⟩:=C.log_mark
    obtain ⟨lam,hlam,hInf⟩:=E.phi_norm
    obtain ⟨F,Fd,Fe,Fp⟩:=exterior_log_increment E.phi_diff (fun z hz H=>E.phi_maps hz (H ▸ hx)) hlam hInf
    have hLhalf:MapsTo (l ∘ L) (S r) half:=by
      intro z hz
      have hN:=E.theta_maps ((C.af.maps (Lm hz)).2)
      change 1<‖θ (R (L z))‖ at hN
      rwa[←le _ (Lm hz),norm_exp,Real.one_lt_exp_iff] at hN
    let v:ℝ→ℂ:=fun t=>((t:ℂ)+(r/2:ℝ)*I)
    have hv:MapsTo v univ (S r):=by
      intro t ht
      change 0<(v t).im∧(v t).im<r
      simpa[v,Complex.add_im,Complex.mul_im] using And.intro (half_pos hr) (half_lt_self hr)
    let W:ℝ→ℂ:=fun t=>F (l (L (v t)))
    have hWc:ContinuousOn W (Icc 0 1):=
      (Fd.continuousOn.comp (ld.continuousOn.comp Ld.continuousOn Lm) hLhalf).comp (by fun_prop)
        (hv.mono_left (subset_univ _))
    have hWe:∀t∈Icc (0:ℝ) 1,exp (W t)=P (v t)-x:=by
      intro t ht
      have hvS:=hv (mem_univ t)
      dsimp[W]
      have hvL : l (L (v t)) ∈ half := hLhalf hvS
      rw[Fe _ hvL,le _ (Lm hvS),E.right _ ((C.af.maps (Lm hvS)).2),Le _ hvS]
    have hW01:W 1=W 0:=by
      have hv01:v 1=v 0+1:=by simp[v,add_comm]
      have hEq:=hLp _ (hv (mem_univ (0:ℝ)))
      rw[hmz,Int.cast_zero,add_zero] at hEq
      dsimp[W];rw[hv01,hEq]
    have hΔ:=wind_eq hWc hWe
    rw[hW01,sub_self] at hΔ
    exact hw ((mul_eq_zero.mp hΔ.symm).resolve_left two_pi_I_ne_zero)
  have hDper:∀z∈S g,D.T (z+1)=D.T z+(1:ℤ):=by intro z hz;simpa using D.per z hz
  have hDint(z:ℂ)(hz:z∈S g)(m:ℤ):D.T (z+m)=D.T z+m:=by
    simpa using actual_peripheral_lift_int_shift hDper z hz m
  have hPbig:MapsTo P (S h) Y:=fun z hz=>hInc (A.af.maps hz)
  obtain ⟨T,Td,Tm,Te,T0⟩:=B.af.lift (S h) (isOpen_S h) (convex_S h) P A.af.diff hPbig
    z₀ (hs hz₀) (D.T (L z₀)) (D.m (Lm hz₀)) (by rw[D.c _ (Lm hz₀),id_eq,Le _ hz₀])
  have hLocal:∀z∈S r,T z=D.T (L z):=
    B.af.uniq (convex_S r).isPreconnected (Td.continuousOn.mono hs) (D.d.continuousOn.comp Ld.continuousOn Lm)
      (Tm.comp hs) (fun z hz=>by rw[Te _ (hs hz),D.c _ (Lm hz),id_eq,Le _ hz]) hz₀ T0
  have hShiftH:MapsTo (fun z:ℂ=>z+1) (S h) (S h):=fun z hz=>by simpa[S] using hz
  have hBase:T (z₀+1)=T z₀+m:=by
    rw[hLocal _ (hShiftR hz₀),hLocal _ hz₀,hLp _ hz₀,hDint _ (Lm hz₀)]
  have hTp:∀z∈S h,T (z+1)=T z+m:=
    B.af.uniq (convex_S h).isPreconnected (Td.continuousOn.comp (by fun_prop) hShiftH)
      (Td.continuousOn.add continuousOn_const) (Tm.comp hShiftH)
      (fun z hz=>by rw[Te _ (hShiftH hz),B.af.per (Tm hz) m,Te _ hz,A.af.period _ hz])
      (hs hz₀) hBase
  let U:ℂ→ℂ:=fun z=>-I*T (I*z)
  have hUd:DifferentiableOn ℂ U (verticalStrip h):=
    (differentiableOn_const (-I)).mul (Td.comp (by fun_prop) rotate_to_horizontal)
  have hUm:MapsTo U (verticalStrip h) (verticalStrip k):=fun z hz=>
    rotate_to_vertical (Tm (rotate_to_horizontal hz))
  have hUp(z:ℂ)(hz:z∈verticalStrip h):U (z+I)=U z+(m:ℂ)*I:=by
    have hs₁:I*z-1∈S h:=by simpa [S] using CanonicalIdeal.add_mem (rotate_to_horizontal hz) (-1:ℤ)
    have hEq:=hTp _ hs₁
    rw[sub_add_cancel] at hEq
    have hEq':T (I*z-1)=T (I*z)-(m:ℂ):=by linear_combination -hEq
    have hArg:I*(z+I)=I*z-1:=by linear_combination I_sq
    dsimp[U];rw[hArg,hEq'];ring
  exact actual_signed_vertical_strip_height_le A.af.h_pos hm0 hUd hUm hUp

end GeneralMultibrot.ActualNormalizedFilledEnd
