/-
The actual increasing reflected transition of one free side
has a genuine finite full interval image in the larger compact
obstacle's universal strip. Its span is at most one real turn
because the literal inclusion has degree one.
-/
module
public import GeneralMultibrot.ActualDLCommonFreeSide
public import GeneralMultibrot.ActualDLNestedVerticalCut

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1500000

theorem actual_free_side_deck_span {h k:ℝ}(hk:0<k){J:ℂ→ℂ}
    (Jp:∀z∈S k,J (z+1)=J z+1)
    {a c:ℝ}(hspan:c≤a+1){b:ℝ→ℝ}
    (bc:ContinuousOn b (Ioo a c))(bm:StrictMonoOn b (Ioo a c))
    (hBack:∀x∈Ioo a c,Tendsto J (𝓝[S k] (b x:ℂ)) (𝓝 (x:ℂ))):
    ∀x∈Ioo a c,∀y∈Ioo a c,b y<b x+1:=by
  intro x hx y hy
  by_contra! hn
  obtain ⟨w,hw,hEq⟩:=isPreconnected_Ioo.intermediate_value hx hy bc
    (show b x+1∈Icc (b x) (b y) from ⟨by linarith,hn⟩)
  have h₀:Tendsto (fun t:ℝ=>J (vert (b x) t)+1) (𝓝[>] (0:ℝ)) (𝓝 ((x:ℂ)+1)):=
    ((hBack x hx).comp (actual_lower_strip_radial_tendsto hk (b x))).add_const _
  have h₁:Tendsto (fun t:ℝ=>J (vert (b w) t)) (𝓝[>] (0:ℝ)) (𝓝 (w:ℂ)):=
    (hBack w hw).comp (actual_lower_strip_radial_tendsto hk (b w))
  have he:(fun t:ℝ=>J (vert (b x) t)+1)=ᶠ[𝓝[>] (0:ℝ)](fun t:ℝ=>J (vert (b w) t)):=by
    filter_upwards [Ioo_mem_nhdsGT hk] with t ht
    have hArg:vert (b w) t=vert (b x) t+1:=by rw [hEq];simp [vert];push_cast;ring
    rw [hArg,Jp _ (vert_mem ht)]
  have hW:w=x+1:=ofReal_injective (by
    simpa using (tendsto_nhds_unique (h₀.congr' he) h₁).symm)
  linarith [hw.2,hx.1]

/-- A continuous strictly increasing side transition with the actual
degree-one span bound has its EXACT image as a single open interval
of positive finite width at most one. -/
theorem actual_free_side_full_interval {a c:ℝ}(hac:a<c){b:ℝ→ℝ}
    (bc:ContinuousOn b (Ioo a c))(bm:StrictMonoOn b (Ioo a c))
    (hSpan:∀x∈Ioo a c,∀y∈Ioo a c,b y<b x+1):
    ∃u v:ℝ,u<v∧v≤u+1∧b '' Ioo a c=Ioo u v:=by
  let E:=b '' Ioo a c
  let x₀:ℝ:=(a+c)/2
  have hx₀:x₀∈Ioo a c:=⟨by dsimp [x₀];linarith,by dsimp [x₀];linarith⟩
  have hEn:E.Nonempty:=⟨b x₀,mem_image_of_mem b hx₀⟩
  have hEa:BddAbove E:=⟨b x₀+1,by rintro _ ⟨x,hx,rfl⟩;exact (hSpan x₀ hx₀ x hx).le⟩
  have hEb:BddBelow E:=⟨b x₀-1,by
    rintro _ ⟨x,hx,rfl⟩
    have he:=hSpan x hx x₀ hx₀
    linarith⟩
  let u:=sInf E
  let v:=sSup E
  have hLower(x:ℝ)(hx:x∈Ioo a c):u≤b x:=csInf_le hEb (mem_image_of_mem b hx)
  have hUpper(x:ℝ)(hx:x∈Ioo a c):b x≤v:=le_csSup hEa (mem_image_of_mem b hx)
  have hSup(x:ℝ)(hx:x∈Ioo a c):v≤b x+1:=csSup_le hEn (by
    rintro _ ⟨y,hy,rfl⟩
    exact (hSpan x hx y hy).le)
  have hSpan':v≤u+1:=by
    have he:v-1≤u:=le_csInf hEn (by
      rintro _ ⟨x,hx,rfl⟩
      have h:=hSup x hx
      linarith)
    linarith
  have hI:∀x∈Ioo a c,b x∈Ioo u v:=by
    intro x hx
    let l:ℝ:=(a+x)/2
    let r:ℝ:=(x+c)/2
    have hl:l∈Ioo a c:=⟨by dsimp [l];linarith [hx.1],by dsimp [l];linarith [hx.1,hx.2]⟩
    have hr:r∈Ioo a c:=⟨by dsimp [r];linarith [hx.1,hx.2],by dsimp [r];linarith [hx.2]⟩
    exact ⟨(hLower l hl).trans_lt (bm hl hx (by dsimp [l];linarith [hx.1])),
      (bm hx hr (by dsimp [r];linarith [hx.2])).trans_le (hUpper r hr)⟩
  refine ⟨u,v,(hI x₀ hx₀).1.trans (hI x₀ hx₀).2,hSpan',subset_antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hI x hx
  · intro z hz
    obtain ⟨l,⟨x,hx,rfl⟩,hl⟩:=exists_lt_of_csInf_lt hEn hz.1
    obtain ⟨r,⟨y,hy,rfl⟩,hr⟩:=exists_lt_of_lt_csSup hEn hz.2
    obtain ⟨w,hw,he⟩:=isPreconnected_Ioo.intermediate_value hx hy bc ⟨hl.le,hr.le⟩
    exact ⟨w,hw,he⟩

/-- Actual raw free side supplies the exact global full interval,
with honest boundary coordinates and both forward/backward limits. -/
theorem actual_nested_free_side_full_extent {U K T:Set ℂ}
    (hU:IsOpen U)(hT:IsCompact T)(hTU:T⊆U)(hKT:K⊆T)
    (A:RingCoordinates U K)(B:RingCoordinates U T)
    (R:ReflectedOrdinaryEnd A.theta A.P A.h)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))(Ji:InjOn J (S B.h))
    (Je:∀z∈S B.h,A.P (J z)=B.P z)(Jp:∀z∈S B.h,J (z+1)=J z+1)
    (JImage:J '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ)
    {a c:ℝ}(hac:a<c)(hSpan:c≤a+1)
    (hFree:∀x∈Ioo a c,R.axisPhase x∉closure (A.theta '' (T\K))):
    ∃b:ℝ→ℝ,∃u v:ℝ,
      ContinuousOn b (Ioo a c)∧StrictMonoOn b (Ioo a c)∧
      u<v∧v≤u+1∧b '' Ioo a c=Ioo u v∧
      ∀x∈Ioo a c,Tendsto (invFunOn J (S B.h)) (𝓝[S A.h] (x:ℂ)) (𝓝 (b x:ℂ))∧
        Tendsto J (𝓝[S B.h] (b x:ℂ)) (𝓝 (x:ℂ)):=by
  obtain ⟨b,bc,bm,hB⟩:=actual_nested_free_side_transition hU hT hTU hKT A B R Jd Ji Je JImage hac hFree
  have hS:=actual_free_side_deck_span (h:=A.h) B.chart.af.h_pos Jp hSpan bc bm (fun x hx=>(hB x hx).2)
  obtain ⟨u,v,hu,hv,hImage⟩:=actual_free_side_full_interval hac bc bm hS
  exact ⟨b,u,v,bc,bm,hu,hv,hImage,hB⟩

end GeneralMultibrot.ActualDLRealAttachment
