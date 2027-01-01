/- The spiral side is a genuine side of one old level-two petal
inside the enlarged preimage tree, not an arbitrary gap of the
larger bush. Transfer it into the fixed old bush's real cover,
and retain the SAME chosen target wave interval and return deck.
The local petal return need only coincide with the sewn return
on its actual low germ. -/
module
public import GeneralMultibrot.ActualDLSpiralAnchoredFreeSide
public import GeneralMultibrot.ActualDLSewnFixedTargetObstacle
public import GeneralMultibrot.ActualDLNestedFreeSideComposition
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLInverseFiniteSideMarks
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2300000

theorem actual_spiral_fixed_side_from_local_petal {U K E T V Q W X:Set ℂ}
    (hU:IsOpen U)(hKn:K.Nonempty)(hEc:IsCompact E)(hT:IsCompact T)(hTU:T⊆U)
    (hKE:K⊆E)(hET:E⊆T)
    (hV:IsOpen V)(hW:IsCompact W)(hWV:W⊆V)(hQW:Q⊆W)
    (A:RingCoordinates U K)(B:RingCoordinates U E)(C:RingCoordinates U T)
    (D₀:RingCoordinates V Q)(D:RingCoordinates V W)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    (RD₀:ReflectedOrdinaryEnd D₀.theta D₀.P D₀.h)
    {J₂:ℂ→ℂ}(J₂d:DifferentiableOn ℂ J₂ (S C.h))(J₂m:MapsTo J₂ (S C.h) (S B.h))
    (J₂i:InjOn J₂ (S C.h))(J₂e:∀z∈S C.h,B.P (J₂ z)=C.P z)
    (J₂p:∀z∈S C.h,J₂ (z+1)=J₂ z+1)(J₂Im:J₂ '' S C.h=S B.h∩(B.P ⁻¹'T)ᶜ)
    {f:ℂ→ℂ}{e Dg:ℕ}(R:ActualWaveReturnCover C D f Dg)
    (hX:IsOpen X)(hKX:K⊆X){μ:ℝ→ℝ}(he:0<e)(μc:Continuous μ)(μm:StrictMono μ)(μs:Surjective μ)
    (μp:∀x,μ (x+1)=μ x+(e:ℝ))
    {L:ℂ→ℂ}(hL:∀x:ℝ,Tendsto L (𝓝[S A.h] (x:ℂ)) (𝓝[S D₀.h] (μ x:ℂ)))
    (hComm:∀x:ℝ,∀ᶠ z in 𝓝[S A.h] (x:ℂ),D₀.P (L z)=f (A.P z))
    (hMap:∀z∈T\K,z∈X\K→f z∈W\Q)
    {Ct:Set ℂ}(hCt:Ct.Finite)(hCtn:Ct.Nonempty)(hCtN:∀q∈Ct,‖q‖=1)
    (hTgt:∀q∈closure (D₀.theta '' (W\Q)),‖q‖=1→q∈Ct)
    {Jt:ℂ→ℂ}(Jtd:DifferentiableOn ℂ Jt (S D.h))(Jtm:MapsTo Jt (S D.h) (S D₀.h))
    (Jti:InjOn Jt (S D.h))(Jte:∀z∈S D.h,D₀.P (Jt z)=D.P z)
    (Jtp:∀z∈S D.h,Jt (z+1)=Jt z+1)(JtIm:Jt '' S D.h=S D₀.h∩(D₀.P ⁻¹'W)ᶜ)
    {n:ℕ}(s:ℕ→ℝ)(hs:∀i<n,s i<s (i+1))(hsp:s n=s 0+1)
    (hCtCover:∀x:ℝ,RD₀.axisPhase x∈Ct↔∃i:Fin n,∃l:ℤ,x=s i+l)
    (Z:TargetFreeSideList D₀ D Jt (n:=n) s)
    {x₀:ℝ}(hOcc:RB.axisPhase x₀∈closure (B.theta '' (T\E))):
    ∃i:Fin n,∃a c:ℝ,∃b:ℝ→ℝ,∃j:ℤ,x₀≤a∧a<c∧c≤x₀+1∧
      StrictMonoOn b (Ioo a c)∧
      (∀x∈Ioo a c,Tendsto J₂ (𝓝[S C.h] (b x:ℂ)) (𝓝 (x:ℂ)))∧
      (∀x∈Ioo a c,RB.axisPhase x∉closure (B.theta '' (T\E)))∧
      ∀z∈Ioo (Z.u i) (Z.v i),∃w∈Ioo a c,R.ν (b w)=z+(j:ℝ):=by
  obtain ⟨J₁,J₁d,J₁m,J₁i,J₁e,J₁p,J₁Im⟩:=actual_nested_ring_inclusion_lift hKE hKn A B
  obtain ⟨J₀d,J₀m,J₀i,J₀e,J₀p,J₀Im⟩:=actual_nested_inclusion_composition hET A B C
    J₁d J₂d J₁m J₂m J₁i J₂i J₁e J₂e J₁p J₂p J₁Im J₂Im
  obtain ⟨Cs,m,hm,hMle,r,hr,hrp,hCsCover,hSrc,hMarks⟩:=
    actual_global_inverse_mark_list A D₀ RA RD₀ hT hTU hX hKX he μm μs μp hL hComm hMap hCt hCtn hCtN hTgt
  let i:Fin m:=⟨0,hm⟩
  have hFree:∀x∈Ioo (r i) (r (i+1)),RA.axisPhase x∉closure (A.theta '' (T\K)):=by
    intro x hx hz
    exact actual_sorted_interval_mark_free RA r hr hrp hCsCover (i:=i) (n:=0)
      (by simpa using hx) (hSrc _ hz (RA.axisPhase_norm x))
  have hOrder:r i<r (i+1):=hr i i.isLt
  have hSpan:r (i+1)≤r i+1:=actual_sorted_mark_span r hr hrp i
  obtain ⟨b₁,b₂,b₀,u,v,huv,hvu,bc₁,bm₁,hIm₁,bc₂,bm₂,hbEq,hFree₂,hb₁,hb₂,hb₀⟩:=
    actual_nested_free_side_two_transitions hU hEc hT hTU hKE hET A B C RA RB
      J₁d J₂d J₁m J₂m J₁i J₂i J₁e J₂e J₁p J₂p J₁Im J₂Im hOrder hSpan hFree
  have hb₀m:StrictMonoOn b₀ (Ioo (r i) (r (i+1))):=by
    intro x hx y hy hxy
    rw [←hbEq x hx,←hbEq y hy]
    exact bm₂ (hIm₁ ▸ mem_image_of_mem _ hx) (hIm₁ ▸ mem_image_of_mem _ hy) (bm₁ hx hy hxy)
  have hCal:=actual_standard_calibration_from_exact_global_marks hU hT hTU (hKE.trans hET)
    hV hW hWV hQW A C D₀ D RA RD₀ J₀d J₀m J₀i J₀e J₀Im
    Jtd Jtm Jti Jte Jtp JtIm R μc μm hL hComm r s hr hrp hs hsp hCsCover hCtCover hSrc hTgt hMarks Z
  obtain ⟨l,j,hCal₀⟩:=hCal i 0 b₀ (by simpa using hb₀m) (by simpa using fun x (hx:x∈Ioo (r i) (r (i+1)))=>(hb₀ x hx).2)
  have hCal₂:∀z∈Ioo (Z.u l) (Z.v l),∃w∈Ioo u v,R.ν (b₂ w)=z+(j:ℝ):=by
    intro z hz
    obtain ⟨x,hx,he⟩:=hCal₀ z hz
    have hx':x∈Ioo (r i) (r (i+1)):=by simpa using hx
    exact ⟨b₁ x,hIm₁ ▸ mem_image_of_mem _ hx',by rw [hbEq _ hx',he]⟩
  obtain ⟨a,c,b,j',ha,hac,hc,hb,hBack,hF,hCal'⟩:=actual_free_side_in_occupied_turn B C D RB J₂p R
    huv hvu hOcc bm₂ (fun x hx=>(hb₂ x hx).2) hFree₂ j hCal₂
  exact ⟨l,a,c,b,j',ha,hac,hc,hb,hBack,hF,hCal'⟩

end GeneralMultibrot.ActualDLRealAttachment
