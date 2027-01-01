/-
Actual sewn-cap low-germ full Theorem B; the full proper cover
need only coincide with the literal local return in its genuine
low germ around the compact hole. No global physical factorization.
Actual Theorem B on the exact target marked side list, from a true
complete fixed-anchor degree-d fibre of the local petal return and
the actual full twice-return proper cover. All nested inclusion
lifts, free slots, deck separation, and canonical metric widths are
constructed.  Works for both physical original rings and genuine
filled pseudo-chart inclusion satisfying the actual cap identities.
-/
module
public import GeneralMultibrot.ActualDLCompleteFibreSlotsLowGerm
public import GeneralMultibrot.ActualDLTargetWaveBuilder

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLOrderedStrip
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2700000

/-- Every marked side of one actual periodic target petal has the
genuine W3/W4 width estimate, on the SAME chosen target ring and
actual canonical four marks. -/
theorem actual_target_wave_family_from_complete_fibre_low_germ
    {U K T W V Q E X O:Set ℂ}
    (hU:IsOpen U)(hUc:IsCompact (closure U))(hKn:K.Nonempty)
    (hT:IsCompact T)(hW:IsCompact W)(hWU:W⊆U)(hKT:K⊆T)(hTW:T⊆W)
    (hV:IsOpen V)(hE:IsCompact E)(hEV:E⊆V)(hQE:Q⊆E)
    (A:RingCoordinates U K)(B:RingCoordinates U T)(C:RingCoordinates U W)
    (D₀:RingCoordinates V Q)(D:RingCoordinates V E)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    (RC:ReflectedOrdinaryEnd C.theta C.P C.h)(RD₀:ReflectedOrdinaryEnd D₀.theta D₀.P D₀.h)
    {ι:ℂ→ℂ}(Ep:EndTransport A.P D₀.P ι A.h D₀.h)(Et:EndTransport B.P D.P ι B.h D.h)
    (hCap:∀z∈T\K,ι z∈E\Q)
    (hi:DifferentiableOn ℂ ι U)(hn:∀z∈U,deriv ι z≠0)
    (hO:IsOpen O)(hOU:O⊆U)(hIO:InjOn ι O)(hTO:T⊆O)
    (hIE:ι '' T=E)(hInv:U∩ι⁻¹'E⊆T)
    (hRegions:∀z∈W\T,∃D:PhysicalAttachment W T (U\T),z∈D.B)
    {Jt:ℂ→ℂ}(Jtd:DifferentiableOn ℂ Jt (S D.h))(Jtm:MapsTo Jt (S D.h) (S D₀.h))(Jti:InjOn Jt (S D.h))
    (Jte:∀z∈S D.h,D₀.P (Jt z)=D.P z)(Jtp:∀z∈S D.h,Jt (z+1)=Jt z+1)
    (JtIm:Jt '' S D.h=S D₀.h∩(D₀.P ⁻¹'E)ᶜ)
    {d:ℕ}(hd:2≤d){F L g:ℂ→ℂ}{Dg Dmax m:ℕ}(hD:0<Dg)(hDm:(Dg:ℝ)≤2^m)(hDmax:Dg≤Dmax)
    (R:ActualWaveReturnCover C D g Dg)
    (hX:IsOpen X)(hKX:K⊆X){μ:ℝ→ℝ}(μc:Continuous μ)(μm:StrictMono μ)(μs:Surjective μ)
    (μp:∀x,μ (x+1)=μ x+(d:ℝ)){a₀:ℝ}{l:ℤ}(ha:μ a₀=a₀+l)
    (hL:∀x:ℝ,Tendsto L (𝓝[S A.h] (x:ℂ)) (𝓝[S A.h] (μ x:ℂ)))
    (hComm:∀x:ℝ,∀ᶠ z in 𝓝[S A.h] (x:ℂ),A.P (L z)=F (A.P z))
    (hLow:∀x:ℝ,∀ᶠ z in 𝓝[S A.h] (x:ℂ),g (A.P z)=(ι∘(F^[2])) (A.P z))
    (hMap:∀ z ∈ W \ K,(z ∈ X \ K) → g z ∈ E \ Q)
    {n:ℕ}{s:ℕ→ℝ}(hs:∀i<n,s i<s (i+1))(hsp:s n=s 0+1)
    {Ct:Set ℂ}(hCt:∀x:ℝ,RD₀.axisPhase x∈Ct↔∃i:Fin n,∃l:ℤ,x=s i+l)
    (hTgt:∀q∈closure (D₀.theta '' (E\Q)),‖q‖=1→q∈Ct)
    (hFiber:∀x:ℝ,RD₀.axisPhase (Ep.k x)∈Ct↔∃j:ℤ,μ x=a₀+j)
    (Z:TargetFreeSideList D₀ D Jt (n:=n) s){M:ℝ}(hM:0≤M)(hC:D.h⁻¹≤M):
    ∀i:Fin n,TargetSideWave D.h (Z.u i) (Z.v i) M Dmax m:=by
  intro i
  by_cases hfull:Z.v i=Z.u i+1
  · exact TargetSideWave.fullTurn hfull
  have hlt:Z.v i<Z.u i+1:=lt_of_le_of_ne (Z.span i) hfull
  obtain ⟨J₁,J₁d,J₁m,J₁i,J₁e,J₁p,J₁Im⟩:=actual_nested_ring_inclusion_lift hKT hKn A B
  obtain ⟨J₂,J₂d,J₂m,J₂i,J₂e,J₂p,J₂Im⟩:=actual_nested_ring_inclusion_lift hTW (hKn.mono hKT) B C
  obtain ⟨t,j,k,S₁,S₂,hOrd⟩:=actual_two_calibrated_slots_from_complete_fibre_low_germ
    hU hT hW hWU hKT hTW hV hE hEV hQE A B C D₀ D RA RB RD₀ Ep Et hCap
    J₁d J₂d J₁m J₂m J₁i J₂i J₁e J₂e J₁p J₂p J₁Im J₂Im Jtd Jtm Jti Jte Jtp JtIm
    hd R hX hKX μc μm μs μp ha hL hComm hLow hMap hs hsp hCt hTgt hFiber Z i
  let Eold:=endTransportShift B D Et t
  obtain ⟨W₀,qMap,qInv,XX,YY,H⟩:=exists_actual_full_wave_rect D.chart.af.h_pos (Z.order i) hlt
  have hTop:∀r∈Ioo 0 B.h, ∃ δ > 0, ∀ z ∈ S C.h, C.h - δ < z.im → r < (J₂ z).im:=
    fun r hr=>actual_nested_ring_upper_escape hU hT hW (hTW.trans hWU) hWU B C J₂m J₂e hr.1 hr.2
  have hjk:=actual_calibrated_same_side_residues B C D RB Eold J₂p R.νm R.νp (Z.order i) hlt S₁ S₂ hOrd
  have hW0:=actual_physical_wave_width hU hUc hT hW hTW hWU B C D RB RC Eold hi hn
    hO hOU hIO hTO hIE hInv J₂d J₂m J₂i J₂e J₂Im hTop hRegions hD hDm R.Fd R.Rd R.Fm R.Rm
    R.FR R.RF R.Fp R.νm R.νL hjk S₁ S₂ H
  have hD':(Dg:ℝ)≤Dmax:=by exact_mod_cast hDmax
  have hNum:2*(Dg:ℝ)*D.h⁻¹≤2*(Dmax:ℝ)*M:=
    mul_le_mul (by linarith) hC (inv_nonneg.mpr D.chart.af.h_pos.le) (by positivity)
  exact TargetSideWave.proper H.base (hW0.trans (by linarith))

end GeneralMultibrot.ActualDLRealAttachment
