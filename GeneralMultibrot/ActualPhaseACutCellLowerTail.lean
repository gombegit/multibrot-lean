/-
Private general-degree Multibrot AL6.6. The actual finite cut-cell
annulus has real sectors determined by its exact integer fibers.
Any cut-free interior point of its chosen lifted low collar has a
continuous physically landed extension to the actual same flower,
without crossing ANY of that cell's standard cuts. Exact deck
indices determine the sector; no arbitrary boundary landing added.
-/
module
public import GeneralMultibrot.CanonicalActualCutFreeLowerTail
public import GeneralMultibrot.ActualPhaseAStandardCutLines

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval Bornology
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalActualRadialCollarLift GeneralMultibrot.CanonicalActualCutFreeLowerTail
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualCutCellSetup GeneralMultibrot.ActualAnnularGateCuts
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.AnnularTurnLift
open GeneralMultibrot.AnnularCollarCover (strip_period_int)
noncomputable section
namespace GeneralMultibrot.ActualPhaseACutCellLowerTail
set_option maxHeartbeats 1600000

/-- A cut-free true source point determines one exact real interval
sector after its actual integer deck shift. The entire interval
projects into the same genuinely cut-free physical sector. -/
theorem actual_cutcell_real_sector {d:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{X Ω K:Set ℂ}
    (B:CutCell hd c X Ω K H){z:ℂ}(hz:z∈S B.h)
    (hFree:B.R (-Complex.I*z)∉⋃i:Fin B.m,B.R '' cutStrip B.h (B.r i)):
    ∃a b:ℝ,a<b∧b≤a+1∧z.re∈Ioo a b∧
      (∀w∈S B.h,w.re∈Ioo a b→B.R (-Complex.I*w)∈(Ω\K)\⋃i:Fin B.m,B.R '' cutStrip B.h (B.r i)):=by
  have hcell:B.R (-Complex.I*z)∈(Ω\K)\⋃i:Fin B.m,B.R '' cutStrip B.h (B.r i):=
    ⟨B.ann.maps (rotate_to_vertical hz),hFree⟩
  obtain ⟨j,w,hw,he⟩:=mem_iUnion.1 (B.sectorPartition.symm ▸ hcell)
  obtain ⟨n,hn⟩:=B.fibers (-Complex.I*z) (rotate_to_vertical hz) w hw.1 he.symm
  have hIm:w.im=-(z.re)+(n:ℝ):=by rw [hn];simp [Complex.mul_im]
  have hMono:∀i j:ℕ,i≤j→j≤B.m→B.r i≤B.r j:=by
    intro i j
    induction j with
    | zero =>
      intro h _
      have he:i=0:=by omega
      rw [he]
    | succ j ih =>
      intro hij hj
      rcases hij.eq_or_lt with he|hlt
      · rw [he]
      · exact (ih (by omega) (by omega)).trans (B.inc j (by omega)).le
  let a:ℝ:= -B.r (j.val+1)+n
  let b:ℝ:= -B.r j.val+n
  have hWidth:B.r (j.val+1)≤B.r j.val+1:=by
    have hlo:=hMono 0 j.val (Nat.zero_le _) j.isLt.le
    have hhi:=hMono (j.val+1) B.m (by omega) le_rfl
    rw [B.period] at hhi
    linarith
  refine ⟨a,b,by dsimp [a,b];linarith [B.inc j j.isLt],by dsimp [a,b];linarith,?_,?_⟩
  · have hAng:=hw.2
    rw [hIm] at hAng
    dsimp [a,b]
    constructor <;> linarith [hAng.1,hAng.2]
  · intro v hv hvR
    let u:ℂ:= -Complex.I*v+(n:ℂ)*Complex.I
    have hu: u∈verticalStrip B.h:=by
      change 0<u.re∧u.re<B.h
      simpa [S,u,Complex.mul_re,Complex.mul_im] using hv
    have huAng:u.im∈Ioo (B.r j) (B.r (j.val+1)):=by
      have hI:u.im= -v.re+(n:ℝ):=by simp [u,Complex.mul_im]
      rw [hI]
      dsimp [a,b] at hvR
      exact ⟨by linarith [hvR.2],by linarith [hvR.1]⟩
    have hP:B.R u=B.R (-Complex.I*v):=by
      dsimp [u]
      exact strip_period_int B.ann.period (rotate_to_vertical hv) n
    have hS:B.R (-Complex.I*v)∈B.R '' cutSector B.h (B.r j) (B.r (j.val+1)):=⟨u,⟨hu,huAng⟩,hP⟩
    exact B.sectorPartition ▸ mem_iUnion.2 ⟨j,hS⟩

/-- Actual annular cell source and arbitrarily chosen global
universal end of the SAME flower admit a true low lifting band. -/
theorem actual_cutcell_global_lower_band {d:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{X Ω K Y:Set ℂ}
    (B:CutCell hd c X Ω K H)(hΩ:IsOpen Ω)(hK:IsClosed K)
    {Q θ:ℂ→ℂ}{k:ℝ}(A:UniversalEnd Y (𝓝ˢ K) θ Q k)(hInc:Ω\K⊆Y):
    ∃E:EndTransport (fun z=>B.R (-Complex.I*z)) Q id B.h k,∃r τ:ℝ,
      0<r∧r<B.h∧0<τ∧τ<k∧InjOn E.T (S r)∧S τ⊆E.T '' S r:=by
  let P:=fun z:ℂ=>B.R (-Complex.I*z)
  let F:=actual_annular_as_lower_AF (hΩ.sdiff hK) B.ann B.onto B.fibers B.low
  exact actual_AF_source_reflected_peripheral_band F A differentiable_id.differentiableOn
    (fun _ hz=>hInc hz) (fun O hO=>F.low O hO) ⟨B.h,B.ann.pos,fun _ _ _ _ e=>e⟩

/-- Any chosen point in the actual global lower end band with a
source annular preimage off the cuts extends to a genuine lower
ideal mark and a genuinely landed curve at the SAME flower. -/
theorem actual_cutcell_global_lower_tail {d:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{X Ω K:Set ℂ}
    (B:CutCell hd c X Ω K H)(hΩ:IsOpen Ω)(hΩb:IsBounded Ω)(hK:IsClosed K)
    {Q:ℂ→ℂ}{k:ℝ}(E:EndTransport (fun z=>B.R (-Complex.I*z)) Q id B.h k)
    {z:ℂ}(hz:z∈S B.h)(hFree:B.R (-Complex.I*z)∉⋃i:Fin B.m,B.R '' cutStrip B.h (B.r i)):
    ∃x:ℝ,∃p∈K,∃α:Path (E.k x:ℂ) (E.T z),∃β:Path p (B.R (-Complex.I*z)),
      ∀t:I,0<t→α t∈S k∧β t∈(Ω\K)\⋃i:Fin B.m,B.R '' cutStrip B.h (B.r i)∧Q (α t)=β t:=by
  obtain ⟨a,b,hab,hb,hzR,hD⟩:=actual_cutcell_real_sector B hz hFree
  let F:=actual_annular_as_lower_AF (hΩ.sdiff hK) B.ann B.onto B.fibers B.low
  obtain ⟨x,hx,p,hp,α,β,hα⟩:=actual_cut_free_lower_tail (Y:=Set.univ) F (hΩb.subset sdiff_subset) hK E hz hab hb hzR hD
  exact ⟨x,p,hp,α,β,hα⟩

end GeneralMultibrot.ActualPhaseACutCellLowerTail
