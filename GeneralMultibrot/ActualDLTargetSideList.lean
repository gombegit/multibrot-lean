/-
The actual finite ordinary target petal side list gives a genuine
whole-tree target side list with exact full open-image intervals.
Each integer translate of the target petal side has the corresponding
integer translate of the SAME whole-tree side interval, derived
using actual degree-one backward/forward ideal mark identities.
-/
module
public import GeneralMultibrot.ActualDLFreeSideExtent
public import GeneralMultibrot.ActualDLTranslatedSideCalibration
public import GeneralMultibrot.ActualDLAdjacentMarkedCalibration

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1300000

lemma actual_sorted_mark_span {n:ℕ}(s:ℕ→ℝ)(hs:∀i<n,s i<s (i+1))(hsp:s n=s 0+1)
    (i:Fin n):s (i.val+1)≤s i+1:=by
  let S':ℕ→ℝ:=fun k=>s (min k n)
  have hMono:Monotone S':=monotone_nat_of_le_succ fun j=>by
    by_cases h:j<n
    · simpa [S',min_eq_left h.le,min_eq_left (show j+1≤n by omega)] using (hs j h).le
    · simp [S',min_eq_right (le_of_not_gt h),min_eq_right (show n≤j+1 by omega)]
  have h0':S' 0≤S' i.val:=hMono (Nat.zero_le i.val)
  have h0:s 0≤s i:=by simpa [S',min_eq_left i.isLt.le] using h0'
  have hn:s (i.val+1)≤s n:=by
    simpa [S',min_eq_left (show i.val+1≤n by omega)] using hMono (show i.val+1≤n by omega)
  linarith

/-- Exact target full-tree ordinary intervals arising from the
true physical target petal's finite real mark list. -/
structure TargetFreeSideList {V Q E:Set ℂ}(C₀:RingCoordinates V Q)(C:RingCoordinates V E)
    (J:ℂ→ℂ){n:ℕ}(s:ℕ→ℝ) where
  b:Fin n→ℝ→ℝ
  u:Fin n→ℝ
  v:Fin n→ℝ
  cont:∀i:Fin n,ContinuousOn (b i) (Ioo (s i) (s (i+1)))
  mono:∀i:Fin n,StrictMonoOn (b i) (Ioo (s i) (s (i+1)))
  order:∀i:Fin n,u i<v i
  span:∀i:Fin n,v i≤u i+1
  image:∀i:Fin n,b i '' Ioo (s i) (s (i+1))=Ioo (u i) (v i)
  forward:∀i:Fin n,∀x∈Ioo (s i) (s (i+1)),Tendsto (invFunOn J (S C.h)) (𝓝[S C₀.h] (x:ℂ)) (𝓝 (b i x:ℂ))
  back:∀i:Fin n,∀x∈Ioo (s i) (s (i+1)),Tendsto J (𝓝[S C.h] (b i x:ℂ)) (𝓝 (x:ℂ))

/-- Genuine target ordinary side coordinates, all finite source
mark list representatives on the same chosen nested ring charts. -/
theorem actual_target_free_side_list {V Q E:Set ℂ}
    (hV:IsOpen V)(hE:IsCompact E)(hEV:E⊆V)(hQE:Q⊆E)
    (C₀:RingCoordinates V Q)(C:RingCoordinates V E)(RC:ReflectedOrdinaryEnd C₀.theta C₀.P C₀.h)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S C.h))(Ji:InjOn J (S C.h))
    (Je:∀z∈S C.h,C₀.P (J z)=C.P z)(Jp:∀z∈S C.h,J (z+1)=J z+1)
    (JImage:J '' S C.h=S C₀.h∩(C₀.P ⁻¹'E)ᶜ)
    {n:ℕ}(s:ℕ→ℝ)(hs:∀i<n,s i<s (i+1))(hsp:s n=s 0+1)
    {Cmarks:Set ℂ}(hC:∀x:ℝ,RC.axisPhase x∈Cmarks↔∃i:Fin n,∃l:ℤ,x=s i+l)
    (hCover:∀q∈closure (C₀.theta '' (E\Q)),‖q‖=1→q∈Cmarks):
    Nonempty (TargetFreeSideList C₀ C J (n:=n) s):=by
  classical
  have hData(i:Fin n):∃(b:ℝ→ℝ)(u v:ℝ),
      ContinuousOn b (Ioo (s i) (s (i+1)))∧StrictMonoOn b (Ioo (s i) (s (i+1)))∧
      u<v∧v≤u+1∧b '' Ioo (s i) (s (i+1))=Ioo u v∧
      ∀x∈Ioo (s i) (s (i+1)),Tendsto (invFunOn J (S C.h)) (𝓝[S C₀.h] (x:ℂ)) (𝓝 (b x:ℂ))∧
        Tendsto J (𝓝[S C.h] (b x:ℂ)) (𝓝 (x:ℂ)):=by
    have hFree:∀x∈Ioo (s i) (s (i+1)),RC.axisPhase x∉closure (C₀.theta '' (E\Q)):=by
      intro x hx hm
      have h:=hCover _ hm (RC.axisPhase_norm x)
      have hNo:=actual_sorted_interval_mark_free RC s hs hsp hC (i:=i) (n:=0) (x:=x) (by simpa using hx)
      exact hNo h
    exact actual_nested_free_side_full_extent hV hE hEV hQE C₀ C RC Jd Ji Je Jp JImage
      (hs i i.isLt) (actual_sorted_mark_span s hs hsp i) hFree
  choose b u v bc bm hOrder hSpan hImg hLimits using hData
  exact ⟨⟨b,u,v,bc,bm,hOrder,hSpan,hImg,fun i x hx=>(hLimits i x hx).1,
    fun i x hx=>(hLimits i x hx).2⟩⟩

/-- A shifted target petal side has the exact corresponding whole
tree side interval (same endpoint pair, added integer translate). -/
theorem actual_shifted_target_free_side {V Q E:Set ℂ}
    (hV:IsOpen V)(hE:IsCompact E)(hEV:E⊆V)(hQE:Q⊆E)
    (C₀:RingCoordinates V Q)(C:RingCoordinates V E)(RC:ReflectedOrdinaryEnd C₀.theta C₀.P C₀.h)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S C.h))(Jm:MapsTo J (S C.h) (S C₀.h))(Ji:InjOn J (S C.h))
    (Je:∀z∈S C.h,C₀.P (J z)=C.P z)(Jp:∀z∈S C.h,J (z+1)=J z+1)
    (JImage:J '' S C.h=S C₀.h∩(C₀.P ⁻¹'E)ᶜ)
    {n:ℕ}{s:ℕ→ℝ}(hs:∀i<n,s i<s (i+1))(hsp:s n=s 0+1)
    {Cmarks:Set ℂ}(hC:∀x:ℝ,RC.axisPhase x∈Cmarks↔∃i:Fin n,∃l:ℤ,x=s i+l)
    (hCover:∀q∈closure (C₀.theta '' (E\Q)),‖q‖=1→q∈Cmarks)
    (W:TargetFreeSideList C₀ C J (n:=n) s)(i:Fin n)(p:ℤ):
    ∃b:ℝ→ℝ,ContinuousOn b (Ioo (s i+p) (s (i+1)+p))∧
      (∀x∈Ioo (s i+p) (s (i+1)+p),Tendsto (invFunOn J (S C.h)) (𝓝[S C₀.h] (x:ℂ)) (𝓝 (b x:ℂ)))∧
      b '' Ioo (s i+p) (s (i+1)+p)=Ioo (W.u i+p) (W.v i+p)∧
      (∀x∈Ioo (s i+p) (s (i+1)+p),RC.axisPhase x∉closure (C₀.theta '' (E\Q))):=by
  have hFree:∀x∈Ioo (s i+p) (s (i+1)+p),RC.axisPhase x∉closure (C₀.theta '' (E\Q)):=by
    intro x hx hm
    exact actual_sorted_interval_mark_free RC s hs hsp hC hx (hCover _ hm (RC.axisPhase_norm x))
  have hlt:s i+(p:ℝ)<s (i+1)+(p:ℝ):=by linarith [hs i i.isLt]
  obtain ⟨b,bc,bm,hB⟩:=actual_nested_free_side_transition hV hE hEV hQE C₀ C RC Jd Ji Je JImage hlt hFree
  have hEq:∀x∈Ioo (s i) (s (i+1)),b (x+p)=W.b i x+p:=by
    intro x hx
    have hx':x+(p:ℝ)∈Ioo (s i+p) (s (i+1)+p):=⟨by linarith [hx.1],by linarith [hx.2]⟩
    exact actual_shifted_backward_mark_eq C₀.chart.af.h_pos C.chart.af.h_pos Jm Ji Jp p
      (W.forward i x hx) (hB _ hx').2
  have hImg:b '' Ioo (s i+p) (s (i+1)+p)=Ioo (W.u i+p) (W.v i+p):=by
    ext z;constructor
    · rintro ⟨x,hx,rfl⟩
      let y:=x-(p:ℝ)
      have hy:y∈Ioo (s i) (s (i+1)):=by dsimp [y];exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
      have h:W.b i y∈Ioo (W.u i) (W.v i):=W.image i ▸ mem_image_of_mem _ hy
      have he:b x=W.b i y+(p:ℝ):=by
        have hh:y+(p:ℝ)=x:=by dsimp [y];ring
        rw [←hh,hEq _ hy]
      rw [he]
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    · intro hz
      have hz':z-(p:ℝ)∈Ioo (W.u i) (W.v i):=⟨by linarith [hz.1],by linarith [hz.2]⟩
      obtain ⟨y,hy,he⟩:=show z-(p:ℝ)∈W.b i '' Ioo (s i) (s (i+1)) from (W.image i).symm ▸ hz'
      exact ⟨y+(p:ℝ),⟨by linarith [hy.1],by linarith [hy.2]⟩,by rw [hEq _ hy,he];ring⟩
  exact ⟨b,bc,fun x hx=>(hB x hx).1,hImg,hFree⟩

end GeneralMultibrot.ActualDLRealAttachment
