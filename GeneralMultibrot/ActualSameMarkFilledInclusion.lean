/-
Private all-degree Multibrot AL1.1: true nonproper marked inclusion
between already filled peripheral disks. Source is punctured only at
the embedded SMALLER common compact K. The exact +1 marked strip lift
is descended and sewn at K using genuine lower filters; no global
injectivity or properness of the inclusion is claimed.
-/
module
public import GeneralMultibrot.ActualStripFilledMap
public import GeneralMultibrot.ActualSameMarkInclusionLift

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.ActualClosedAnnularQuotient GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ActualUniversalEndFilledChart GeneralMultibrot.ActualStripFilledMap
noncomputable section
namespace GeneralMultibrot.ActualSameMarkFilledInclusion
set_option maxHeartbeats 1500000

/-- True entire annular chart on the already-filled disk minus smaller
compact K, from the complete actual cyclic universal strip fibers. -/
theorem actual_source_round_chart {D C:Set ℂ}{P θ:ℂ→ℂ}{h:ℝ}
    (hX:IsOpen (D\C))(A:UniversalEnd (D\C) (𝓝ˢ C) θ P h)
    (hFib:∀z∈S h,∀w∈S h,P z=P w→∃n:ℤ,w=z+n):
    ∃J:ℂ→ℂ,DifferentiableOn ℂ J (roundAnnulus h)∧BijOn J (roundAnnulus h) (D\C)∧
      (∀z∈verticalStrip h,J (annularExp z)=P (I*z))∧
      ∀t>0,∃O∈𝓝ˢ C,O∩(D\C)⊆(J∘annularExp) '' verticalStrip (min t h):=by
  obtain ⟨J,hJd,hJm,_,hJ⟩:=actual_AF_round_immersion hX A.af
  have hJi:InjOn J (roundAnnulus h):=by
    intro u hu v hv he
    obtain ⟨z,hz,rfl⟩:u∈annularExp '' verticalStrip h:=by rwa [annularExp_image]
    obtain ⟨w,hw,rfl⟩:v∈annularExp '' verticalStrip h:=by rwa [annularExp_image]
    rw [hJ z hz,hJ w hw] at he
    obtain ⟨n,hn⟩:=hFib _ (rotate_to_horizontal hz) _ (rotate_to_horizontal hw) he
    have h:w=z+(-(n:ℂ))*I:=by linear_combination (-I)*hn+(w-z)*I_sq
    rw [h,show -(n:ℂ)=((-n:ℤ):ℂ) by push_cast;ring,GeneralMultibrot.ActualLogCollarCone.annular_period_int]
  have hJs:SurjOn J (roundAnnulus h) (D\C):=by
    intro w hw
    obtain ⟨z,hz,rfl⟩:=A.af.surj w hw
    refine ⟨annularExp (-I*z),annularExp_maps (rotate_to_vertical hz),?_⟩
    rw [hJ _ (rotate_to_vertical hz)]
    congr 1;linear_combination (-z)*I_sq
  refine ⟨J,hJd,⟨hJm,hJi,hJs⟩,hJ,?_⟩
  intro t ht
  obtain ⟨O,hO,hOnto⟩:=A.onto t ht
  refine ⟨O,hO,?_⟩
  intro x hx
  obtain ⟨s,hs,rfl⟩:=hOnto hx
  have hsH:s∈S h:=⟨hs.1,hs.2.trans_le (min_le_right _ _)⟩
  refine ⟨-I*s,rotate_to_vertical hs,?_⟩
  rw [Function.comp_apply,hJ _ (rotate_to_vertical hsH)]
  congr 1;linear_combination (-s)*I_sq

/-- Actual filled inclusion with shared smaller K; outer projection may
be a nonproper immersion. Its local derivative is nonzero throughout
D by true physical commuting and the actual Q source derivative. -/
theorem actual_smaller_hole_filled_inclusion {D D' C C' K V V' Y:Set ℂ}
    {Q Q' P P' θ J':ℂ→ℂ}{H H':ℂ≃ₜℂ}{h k:ℝ}
    (hD:IsOpen D)(hD':IsOpen D')(hC:IsClosed C)
    (hHC:H '' K=C)(hHC':H' '' K=C')(hKV:K⊆V)(hKV':K⊆V')
    (hVo:IsOpen V)(hV'o:IsOpen V')(hHD:H '' V⊆D)(hHD':H' '' V'⊆D')
    (hH'D:DifferentiableOn ℂ H' V')(hQ:DifferentiableOn ℂ Q D)(hQ':DifferentiableOn ℂ Q' D')
    (hQn:∀w∈D,deriv Q w≠0)(hQH:EqOn (Q∘H) id V)(hQH':EqOn (Q'∘H') id V')
    (hQm:MapsTo Q (D\C) Y)
    (A:UniversalEnd (D\C) (𝓝ˢ C) (θ∘Q) P h)
    (B:UniversalEnd Y (𝓝ˢ K) θ P' k)
    (hFib:∀z∈S h,∀w∈S h,P z=P w→∃n:ℤ,w=z+n)
    (hJ'd:DifferentiableOn ℂ J' (roundAnnulus k))(hJ'b:BijOn J' (roundAnnulus k) (D'\C'))
    (hJ'Eq:∀z∈verticalStrip k,Q' (J' (annularExp z))=P' (I*z))
    (hTgtLow:∀O∈𝓝ˢ C',∃ε>0,∀z∈verticalStrip k,z.re<ε→J' (annularExp z)∈O):
    ∃G:ℂ→ℂ,DifferentiableOn ℂ G D∧MapsTo G D D'∧MapsTo G C C'∧
      (∀w∈D,Q' (G w)=Q w)∧(∀w∈D,deriv G w≠0):=by
  have hX:IsOpen (D\C):=hD.sdiff hC
  obtain ⟨J,hJd,hJb,hJ,hSrcOnto⟩:=actual_source_round_chart hX A hFib
  have hEnd:∀O∈𝓝ˢ K,∃δ>0,∀z∈S h,z.im<δ→Q (P z)∈O:=by
    intro O hO
    let V₀:=V∩interior O
    have hV₀:IsOpen V₀:=hVo.inter isOpen_interior
    have hKV₀:K⊆V₀:=fun x hx=>⟨hKV hx,mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hO _ hx)⟩
    have hH₀:H '' V₀∈𝓝ˢ C:=(H.isOpenMap _ hV₀).mem_nhdsSet.mpr (hHC ▸ image_mono hKV₀)
    obtain ⟨δ,hδ,hNear⟩:=A.af.low _ hH₀
    refine ⟨δ,hδ,?_⟩
    intro z hz hzi
    obtain ⟨w,hw,hEq⟩:=hNear z hz hzi
    rw [←hEq,show Q (H w)=w from hQH hw.1]
    exact interior_subset hw.2
  obtain ⟨T,hTd,hTm,hTe,hTp,hTlow⟩:=GeneralMultibrot.ActualSameMarkInclusionLift.actual_same_mark_low_inclusion_lift A B
    (hQ.mono sdiff_subset) hQm (fun _ _=>rfl) hEnd
  let U:ℂ→ℂ:=fun z=>-I*T (I*z)
  have hUd:DifferentiableOn ℂ U (verticalStrip h):=(hTd.comp (by fun_prop) rotate_to_horizontal).const_mul _
  have hUm:MapsTo U (verticalStrip h) (verticalStrip k):=fun z hz=>rotate_to_vertical (hTm (rotate_to_horizontal hz))
  have hUp:∀z∈verticalStrip h,U (z+I)=U z+(1:ℤ)*I:=by
    intro z hz
    have hp:=hTp (I*z-1) (by simpa [S] using CanonicalIdeal.add_mem (rotate_to_horizontal hz) (-1:ℤ))
    have hE:T (I*z-1)=T (I*z)-1:=by rw [sub_add_cancel] at hp;linear_combination -hp
    dsimp [U]
    rw [show I*(z+I)=I*z-1 by linear_combination I_sq,hE]
    push_cast;ring
  have hULow:∀η>0,∃ε>0,∀z∈verticalStrip h,z.re<ε→(U z).re<η:=by
    intro η hη
    obtain ⟨ε,hε,hLow⟩:=hTlow η hη
    exact ⟨ε,hε,fun z hz h=>by simpa [U] using hLow _ (rotate_to_horizontal hz) (by simpa using h)⟩
  have hURel:∀z∈verticalStrip h,Q' (J' (annularExp (U z)))=id (Q (J (annularExp z))):=by
    intro z hz
    rw [hJ'Eq _ (hUm hz),hJ z hz]
    change P' (I*U z)=Q (P (I*z))
    rw [show I*U z=T (I*z) by dsimp [U];linear_combination (-T (I*z))*I_sq]
    exact hTe _ (rotate_to_horizontal hz)
  obtain ⟨G,hGd,hGM,hGC,hRel,_⟩:=actual_strip_filled_map hD hD' hC hHC hHC' hKV hKV' hVo hV'o hHD hHD'
    hH'D hQ hQH hQH' differentiableOn_id (fun _ hz=>hz) hJd hJb hJ'd hJ'b hUd hUm hUp hURel hULow hSrcOnto hTgtLow
  refine ⟨G,hGd,hGM,hGC,hRel,?_⟩
  intro w hw hn
  have h1:HasDerivAt (Q'∘G) (deriv Q' (G w)*deriv G w) w:=
    ((hQ'.differentiableAt (hD'.mem_nhds (hGM hw))).hasDerivAt).comp w
      ((hGd.differentiableAt (hD.mem_nhds hw)).hasDerivAt)
  have he:Q'∘G=ᶠ[𝓝 w]Q:=by filter_upwards [hD.mem_nhds hw] with v hv;exact hRel v hv
  have h2:deriv Q w=deriv Q' (G w)*deriv G w:=(h1.congr_of_eventuallyEq he.symm).deriv
  rw [hn,mul_zero] at h2
  exact hQn w hw h2

end GeneralMultibrot.ActualSameMarkFilledInclusion
