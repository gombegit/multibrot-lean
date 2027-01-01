/- Exact H4 common old-line inclusion. Two genuine one-hole
collar components determine the original universal-cover lift of
ANY physical fine middle in the same properly marked fine class.
The actual reference member selects the inclusion once. Literal
coarse middle paths with the same attached prefix/suffix collars
have exactly that lift, not a leaf-dependent integer translate.
No globally injective projection assumption is used. -/
module
public import GeneralMultibrot.ActualDLWholePrefixDeck
public import GeneralMultibrot.ActualDLH4ProperMiddle
public import GeneralMultibrot.CanonicalStripAutomorphism

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.ActualDLRoofDeckUniqueness
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2400000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- True cyclic fibers in a degree-one lifted physical collar
give exact integer deck, including points outside a thin ideal
end neighborhood of the full old universal cover. -/
theorem actual_H4_same_lower_collar_deck {Y W:Set ℂ}{N M:Filter ℂ}{P Q L:ℂ→ℂ}{h k:ℝ}
    (A:AF Y N P h)(B:AF W M Q k)
    (Lm:MapsTo L (S k) (S h))(Le:∀z∈S k,P (L z)=Q z)
    (Lp:∀z∈S k,∀n:ℤ,L (z+(n:ℂ))=L z+n)
    (hFib:∀z∈S k,∀w∈S k,Q z=Q w→∃n:ℤ,w=z+n)
    {u v:ℂ}(hu:u∈L '' S k)(hv:v∈L '' S k)(hP:P u=P v):
    ∃n:ℤ,v=u+n:=by
  obtain ⟨a,ha,rfl⟩:=hu
  obtain ⟨b,hb,rfl⟩:=hv
  obtain ⟨n,hn⟩:=hFib a ha b hb (by rw [←Le _ ha,←Le _ hb,hP])
  exact ⟨n,by rw [hn,Lp _ ha n]⟩

/-- Exact common old middle line: both candidate lifts enter the
same ACTUAL attached lower and far collars. The true lower
annular degree fixes their deck displacement; the selected far
roof has disjoint translates, so that displacement is ZERO. -/
theorem actual_H4_same_two_collar_middle {κ:Type*}{Y W₀ W₁:Set ℂ}{N:κ→Filter ℂ}
    {Q:κ→ℂ→ℂ}{k:κ→ℝ}(H:Sys Y N Q k)(b:Arc Q k)
    {P₀ P₁ L₀ L₁:ℂ→ℂ}{h₀ h₁:ℝ}{N₀ N₁:Filter ℂ}
    (A₀:AF W₀ N₀ P₀ h₀)(A₁:AF W₁ N₁ P₁ h₁)
    (hW₁:IsOpen W₁)(hWY₁:W₁⊆Y)
    (L₀m:MapsTo L₀ (S h₀) (S (k b.e)))(L₀e:∀z∈S h₀,Q b.e (L₀ z)=P₀ z)
    (L₀p:∀z∈S h₀,∀n:ℤ,L₀ (z+(n:ℂ))=L₀ z+n)
    (hFib₀:∀z∈S h₀,∀w∈S h₀,P₀ z=P₀ w→∃n:ℤ,w=z+n)
    (L₁d:DifferentiableOn ℂ L₁ (S h₁))(L₁m:MapsTo L₁ (S h₁) (S (k b.f)))
    (L₁e:∀z∈S h₁,Q b.f (L₁ z)=P₁ z)
    (hFib₁:∀z∈S h₁,∀w∈S h₁,P₁ z=P₁ w→∃n:ℤ,w=z+n)
    (L₁low:∃ε>0,∀z∈S h₁,z.im<ε→L₁ z∈S (k b.f/2))
    {g j:ℝ→ℂ}(gc:ContinuousOn g Ipar)(jc:ContinuousOn j Ipar)
    (gm:MapsTo g Ipar (S (k b.e)))(jm:MapsTo j Ipar (S (k b.e)))
    (hPhys:∀t∈Ipar,Q b.e (g t)=Q b.e (j t))
    (hLow:∀ᶠ t in 𝓝[>] (0:ℝ),g t∈L₀ '' S h₀∧j t∈L₀ '' S h₀)
    (hHigh:∀ᶠ t in 𝓝[<] (1:ℝ),g t∈(b.T' ∘ L₁) '' S h₁∧j t∈(b.T' ∘ L₁) '' S h₁):
    ∀t∈Ipar,g t=j t:=by
  obtain ⟨t₀,ht₀,hg,hj⟩:=((show ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ipar from Ioo_mem_nhdsGT one_pos).and hLow).exists
  obtain ⟨n,hn⟩:=actual_H4_same_lower_collar_deck (H.af b.e) A₀ L₀m L₀e L₀p hFib₀ hg hj (hPhys _ ht₀)
  have hEq:∀t∈Ipar,j t=g t+n:=(H.af b.e).uniq isPreconnected_Ioo jc (gc.add continuousOn_const) jm
    (fun t ht=>by rw [(H.af b.e).per (gm ht) n];exact (hPhys _ ht).symm) ht₀ hn
  obtain ⟨t₁,ht₁,hg',hj'⟩:=((show ∀ᶠ t:ℝ in 𝓝[<] 1,t∈Ipar from Ioo_mem_nhdsLT one_pos).and hHigh).exists
  obtain ⟨w,hw,hwEq⟩:=hg'
  have Ld:ContinuousOn (b.T' ∘ L₁) (S h₁):=b.L.d'.continuousOn.comp L₁d.continuousOn L₁m
  have Lm:MapsTo (b.T' ∘ L₁) (S h₁) (S (k b.e)):=b.L.m'.comp L₁m
  have Le:∀z∈S h₁,Q b.e ((b.T' ∘ L₁) z)=P₁ z:=by
    intro z hz;change Q b.e (b.T' (L₁ z))=P₁ z
    rw [b.L.symm.c _ (L₁m hz),L₁e _ hz]
  have hMem:b.T' (L₁ w)+(n:ℂ)∈connectedComponentIn (S (k b.e)∩(Q b.e)⁻¹'W₁) (b.T' (L₁ w)):=by
    change (b.T' ∘ L₁) w+n∈connectedComponentIn _ ((b.T' ∘ L₁) w)
    rw [actual_whole_collar_component H A₁ hW₁ hWY₁ Ld Lm Le w hw,hwEq,←hEq _ ht₁]
    exact hj'
  have hn0:=actual_whole_collar_translate_zero H b A₁ hW₁ hWY₁ L₁d L₁m L₁e hFib₁ L₁low w hw n hMem
  intro t ht
  simpa [hn0] using (hEq t ht).symm

/-- A genuine lower collar image is a connected component of the
projected collar. An actual low germ of a chosen inclusion, pinned
by one reference approach, therefore maps the WHOLE low strip
into that same physical collar component. -/
theorem actual_H4_low_strip_in_one_collar {κ:Type*}{Y W:Set ℂ}{N:κ→Filter ℂ}
    {Q:κ→ℂ→ℂ}{k:κ→ℝ}(H:Sys Y N Q k){e:κ}
    {P L:ℂ→ℂ}{h:ℝ}{N₀:Filter ℂ}(A:AF W N₀ P h)(hW:IsOpen W)(hWY:W⊆Y)
    (Ld:ContinuousOn L (S h))(Lm:MapsTo L (S h) (S (k e)))(Le:∀z∈S h,Q e (L z)=P z)
    {r:ℝ}(hr:0<r){J:ℂ→ℂ}(Jc:ContinuousOn J (S r))
    (Jm:MapsTo J (S r) (S (k e)))(hProj:∀z∈S r,Q e (J z)∈W)
    {z₀:ℂ}(hz₀:z₀∈S r)(h0:J z₀∈L '' S h):
    ∀z∈S r,J z∈L '' S h:=by
  obtain ⟨w,hw,he⟩:=h0
  have hConn:IsPreconnected (J '' S r):=(convex_S r).isPreconnected.image _ Jc
  have hIn:J '' S r⊆S (k e)∩(Q e)⁻¹'W:=by
    rintro z ⟨x,hx,rfl⟩;exact ⟨Jm hx,hProj _ hx⟩
  have hSub: J '' S r⊆connectedComponentIn (S (k e)∩(Q e)⁻¹'W) (J z₀):=
    hConn.subset_connectedComponentIn (mem_image_of_mem _ hz₀) hIn
  rw [←he,actual_whole_collar_component H A hW hWY Ld Lm Le w hw] at hSub
  exact fun z hz=>hSub (mem_image_of_mem _ hz)

end GeneralMultibrot.ActualDLRealAttachment
