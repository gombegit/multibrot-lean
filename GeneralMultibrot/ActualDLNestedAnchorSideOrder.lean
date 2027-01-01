/-
The actual spiral marking implication, using exact real anchors in
two nested physical ordinary ends.  A real ideal point of the
larger obstacle, reached at a true attached old component, fixes
which side all smaller/larger new real labels occupy relative to
one genuine common free-side interval.  The proof uses the actual
vertical-cut obstruction, not a linear angular assumption.
-/
module
public import GeneralMultibrot.ActualDLArcOverSharedSide

@[expose] public section
open Set Filter Topology Complex
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1600000

/-- Actual attached anchor in the older strip, with a true approach
through the larger-obstacle strip. Every interior mark of a common
free side to its right has larger new real coordinate, and vice
versa. -/
theorem actual_nested_anchor_orders_free_side {h k:ℝ}(hh:0<h)(hk:0<k)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S k))(Jm:MapsTo J (S k) (S h))(Ji:InjOn J (S k))
    (hTop:∀r∈Ioo 0 h,∃ δ > 0,∀z∈S k,k - δ < z.im → r < (J z).im)
    {u v:ℝ}{b:ℝ→ℝ}(bMono:StrictMonoOn b (Ioo u v))
    (bLim:∀x∈Ioo u v,Tendsto J (𝓝[S k] (b x:ℂ)) (𝓝 (x:ℂ)))
    {g γ:ℝ→ℂ}(gc:ContinuousOn g (Icc 0 1))
    (hg:∀t∈Ioo 0 1,γ t∈S k∧g t=J (γ t))
    {x y:ℝ}(hC:ContactWitness h k J x (g 0))
    (hLim:Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 (y:ℂ))):
    (x≤u→∀w∈Ioo u v,y<b w)∧(v≤x→∀w∈Ioo u v,b w<y):=by
  obtain ⟨C,hCc,hCp,hx,hg0,hC⟩:=hC
  have hLeft(xu:x≤u)(w:ℝ)(hw:w∈Ioo u v):y≤b w:=by
    by_contra! h
    let r:ℝ:=(w+v)/2
    have hwr:w<r:=by dsimp [r];linarith [hw.2]
    have hr:r∈Ioo u v:=⟨hw.1.trans hwr,by dsimp [r];linarith [hw.2]⟩
    exact actual_nested_endpoint_wrong_side hh hk Jd Jm Ji hTop (bLim _ hw) (bLim _ hr)
      hCc hCp hx hC gc hg0 hg hLim (Or.inl ⟨xu.trans_lt hw.1,hwr,bMono hw hr hwr,h⟩)
  have hRight(vx:v≤x)(w:ℝ)(hw:w∈Ioo u v):b w≤y:=by
    by_contra! h
    let r:ℝ:=(u+w)/2
    have hrw:r<w:=by dsimp [r];linarith [hw.1]
    have hr:r∈Ioo u v:=⟨by dsimp [r];linarith [hw.1],hrw.trans hw.2⟩
    exact actual_nested_endpoint_wrong_side hh hk Jd Jm Ji hTop (bLim _ hw) (bLim _ hr)
      hCc hCp hx hC gc hg0 hg hLim (Or.inr ⟨hrw,hw.2.trans_le vx,bMono hr hw hrw,h⟩)
  constructor
  · intro xu w hw
    let r:ℝ:=(u+w)/2
    have hrw:r<w:=by dsimp [r];linarith [hw.1]
    have hr:r∈Ioo u v:=⟨by dsimp [r];linarith [hw.1],hrw.trans hw.2⟩
    exact (hLeft xu _ hr).trans_lt (bMono hr hw hrw)
  · intro vx w hw
    let r:ℝ:=(w+v)/2
    have hwr:w<r:=by dsimp [r];linarith [hw.2]
    have hr:r∈Ioo u v:=⟨hw.1.trans hwr,by dsimp [r];linarith [hw.2]⟩
    exact (bMono hw hr hwr).trans_le (hRight vx _ hr)

/-- Conversely, the endpoint's new real coordinate lying strictly
to one side of every free mark forces its *old physical attachment
mark* to lie on the corresponding side of the entire old interval.
This includes singleton old ideal contacts. -/
theorem actual_nested_free_side_orders_contact {h k:ℝ}(hh:0<h)(hk:0<k)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S k))(Jm:MapsTo J (S k) (S h))(Ji:InjOn J (S k))
    (hTop:∀r∈Ioo 0 h,∃ δ > 0,∀z∈S k,k - δ < z.im → r < (J z).im)
    {u v:ℝ}(huv:u<v){b:ℝ→ℝ}(bMono:StrictMonoOn b (Ioo u v))
    (bLim:∀x∈Ioo u v,Tendsto J (𝓝[S k] (b x:ℂ)) (𝓝 (x:ℂ)))
    {g γ:ℝ→ℂ}(gc:ContinuousOn g (Icc 0 1))
    (hg:∀t∈Ioo 0 1,γ t∈S k∧g t=J (γ t))
    {x y:ℝ}(hC:ContactWitness h k J x (g 0))
    (hLim:Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 (y:ℂ))):
    ((∀w∈Ioo u v,y<b w)→x≤u)∧((∀w∈Ioo u v,b w<y)→v≤x):=by
  obtain ⟨C,hCc,hCp,hx,hg0,hC⟩:=hC
  constructor
  · intro h
    by_contra! hx'
    let w:ℝ:=(u+min x v)/2
    have hm:u<min x v:=lt_min hx' huv
    have hw:w∈Ioo u v:=⟨by dsimp [w];linarith,by dsimp [w];linarith [min_le_right x v]⟩
    have hwx:w<x:=by dsimp [w];linarith [min_le_left x v]
    let r:ℝ:=(u+w)/2
    have hrw:r<w:=by dsimp [r];linarith [hw.1]
    have hr:r∈Ioo u v:=⟨by dsimp [r];linarith [hw.1],hrw.trans hw.2⟩
    exact actual_nested_endpoint_wrong_side hh hk Jd Jm Ji hTop (bLim _ hw) (bLim _ hr)
      hCc hCp hx hC gc hg0 hg hLim (Or.inr ⟨hrw,hwx,bMono hr hw hrw,h _ hw⟩)
  · intro h
    by_contra! hx'
    let w:ℝ:=(max x u+v)/2
    have hm:max x u<v:=max_lt hx' huv
    have hw:w∈Ioo u v:=⟨by dsimp [w];linarith [le_max_right x u],by dsimp [w];linarith⟩
    have hxw:x<w:=by dsimp [w];linarith [le_max_left x u]
    let r:ℝ:=(w+v)/2
    have hwr:w<r:=by dsimp [r];linarith [hw.2]
    have hr:r∈Ioo u v:=⟨hw.1.trans hwr,by dsimp [r];linarith [hw.2]⟩
    exact actual_nested_endpoint_wrong_side hh hk Jd Jm Ji hTop (bLim _ hw) (bLim _ hr)
      hCc hCp hx hC gc hg0 hg hLim (Or.inl ⟨hxw,hwr,bMono hw hr hwr,h _ hw⟩)

/-- Exact physical spiral implication: compare new real endpoint
labels with the one actual anchor; the old physical contact then
lies on the appropriate side of the same common free interval. -/
theorem actual_nested_anchor_transfers_contact_order {h k:ℝ}(hh:0<h)(hk:0<k)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S k))(Jm:MapsTo J (S k) (S h))(Ji:InjOn J (S k))
    (hTop:∀r∈Ioo 0 h,∃ δ > 0,∀z∈S k,k - δ < z.im → r < (J z).im)
    {u v:ℝ}(huv:u<v){b:ℝ→ℝ}(bMono:StrictMonoOn b (Ioo u v))
    (bLim:∀x∈Ioo u v,Tendsto J (𝓝[S k] (b x:ℂ)) (𝓝 (x:ℂ)))
    {g₀ γ₀ g₁ γ₁:ℝ→ℂ}(gc₀:ContinuousOn g₀ (Icc 0 1))(gc₁:ContinuousOn g₁ (Icc 0 1))
    (hg₀:∀t∈Ioo 0 1,γ₀ t∈S k∧g₀ t=J (γ₀ t))
    (hg₁:∀t∈Ioo 0 1,γ₁ t∈S k∧g₁ t=J (γ₁ t))
    {x₀ y₀ x₁ y₁:ℝ}(hC₀:ContactWitness h k J x₀ (g₀ 0))
    (hC₁:ContactWitness h k J x₁ (g₁ 0))
    (hLim₀:Tendsto γ₀ (𝓝[>] (0:ℝ)) (𝓝 (y₀:ℂ)))
    (hLim₁:Tendsto γ₁ (𝓝[>] (0:ℝ)) (𝓝 (y₁:ℂ))):
    (x₀≤u→y₁≤y₀→x₁≤u)∧(v≤x₀→y₀≤y₁→v≤x₁):=by
  obtain ⟨hL,hR⟩:=actual_nested_anchor_orders_free_side hh hk Jd Jm Ji hTop bMono bLim gc₀ hg₀ hC₀ hLim₀
  obtain ⟨hL',hR'⟩:=actual_nested_free_side_orders_contact hh hk Jd Jm Ji hTop huv bMono bLim gc₁ hg₁ hC₁ hLim₁
  exact ⟨fun hx hy=>hL' (fun w hw=>hy.trans_lt (hL hx _ hw)),
    fun hx hy=>hR' (fun w hw=>(hR hx _ hw).trans_le hy)⟩

end GeneralMultibrot.ActualDLRealAttachment
