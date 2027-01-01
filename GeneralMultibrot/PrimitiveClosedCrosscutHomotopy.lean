/- Finite truncation of a proper interior homotopy after actual collar
compression.  No extension of the original homotopy to boundary
points, or angular convergence of its tails, is assumed. -/
module
public import GeneralMultibrot.PrimitiveRingCompression
public import GeneralMultibrot.RouteArcCount
@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped unitInterval
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteArcCount
open GeneralMultibrot.PrimitiveRingCompression
namespace GeneralMultibrot.PrimitiveClosedCrosscutHomotopy
set_option maxHeartbeats 1600000
local notation "J" => Set.Ioo (0:ℝ) 1
variable {X:Type}[TopologicalSpace X][T2Space X]
variable {V C₀ C₁:Set X}
variable (K:unitInterval×X→X)(hK:Continuous K)
variable (hK0:∀x,K (0,x)=x)(hKV:∀s x,x∈V→K (s,x)∈V)
variable (hKfix0:∀s x,x∈C₀→K (s,x)∈C₀)(hKfix1:∀s x,x∈C₁→K (s,x)∈C₁)
variable {ε:ℝ}(hε:0<ε)(hε':ε<1/2)

def truncate (s t:unitInterval):unitInterval:=
  ⟨(s:ℝ)*ε+(1-2*(s:ℝ)*ε)*(t:ℝ),by
    have h1:0≤(s:ℝ)*ε:=mul_nonneg s.property.1 hε.le
    have h2:(s:ℝ)*ε≤ε:=mul_le_of_le_one_left hε.le s.property.2
    have h3:0≤1-2*(s:ℝ)*ε:=by linarith
    constructor
    · exact add_nonneg h1 (mul_nonneg h3 t.property.1)
    · nlinarith [mul_nonneg (sub_nonneg.2 t.property.2) h3]⟩
theorem truncate_cont:Continuous (fun z:unitInterval×unitInterval=>truncate hε hε' z.1 z.2):=by
  apply Continuous.subtype_mk
  fun_prop
@[simp] theorem truncate_zero (t:unitInterval):truncate hε hε' 0 t=t:=by apply Subtype.ext;simp [truncate]
theorem truncate_left (s:unitInterval):(truncate hε hε' s 0:ℝ)≤ε:=by
  change (s:ℝ)*ε+(1-2*(s:ℝ)*ε)*0≤ε
  simpa using mul_le_of_le_one_left hε.le s.property.2
theorem truncate_right (s:unitInterval):1-ε≤(truncate hε hε' s 1:ℝ):=by
  have h2:(s:ℝ)*ε≤ε:=mul_le_of_le_one_left hε.le s.property.2
  change 1-ε≤(s:ℝ)*ε+(1-2*(s:ℝ)*ε)*1
  linarith

def interiorParam (t:unitInterval):J:=
  ⟨ε+(1-2*ε)*(t:ℝ),by
    have h:0<1-2*ε:=by linarith
    constructor
    · nlinarith [mul_nonneg h.le t.property.1]
    · nlinarith [mul_nonneg h.le (sub_nonneg.2 t.property.2)]⟩
theorem interior_param_cont:Continuous (interiorParam hε hε'):=by
  apply Continuous.subtype_mk
  fun_prop
@[simp] theorem interior_eq_truncate (t:unitInterval):
    (⟨(interiorParam hε hε' t:ℝ),(interiorParam hε hε' t).property.1.le,(interiorParam hε hε' t).property.2.le⟩:unitInterval)=
      truncate hε hε' 1 t:=by apply Subtype.ext;simp [interiorParam,truncate]
@[simp] theorem interior_zero:(interiorParam hε hε' 0:ℝ)=ε:=by simp [interiorParam]
@[simp] theorem interior_one:(interiorParam hε hε' 1:ℝ)=1-ε:=by simp [interiorParam];ring

variable {a:unitInterval→X}
include hK hK0 hKV hKfix0 hKfix1 in
/-- A closed actual path is relatively homotopic to its compressed
finite middle, provided the compression puts its two small closed
tails on their genuine contour marks. -/
theorem closed_to_middle (ha:Continuous a)(hV:∀t,a t∈V)(hA0:a 0∈C₀)(hA1:a 1∈C₁)
    (hTail0:∀t:unitInterval,(t:ℝ)≤ε→K (1,a t)∈C₀)
    (hTail1:∀t:unitInterval,1-ε≤(t:ℝ)→K (1,a t)∈C₁):
    Hom V C₀ C₁ a (fun t=>K (1,a (truncate hε hε' 1 t))):=by
  let H:unitInterval×unitInterval→X:=fun z=>K (z.1,a z.2)
  have hH:Continuous H:=hK.comp (continuous_fst.prodMk (ha.comp continuous_snd))
  have h1:=Hom.of_map (S:=V) (B:=C₀) (B':=C₁) (H:=H) hH
    (fun z=>hKV _ _ (hV _)) (fun s=>hKfix0 _ _ hA0) (fun s=>hKfix1 _ _ hA1)
  have hα:Hom V C₀ C₁ a (fun t=>K (1,a t)):=by simpa [H,hK0] using h1
  let T:unitInterval×unitInterval→X:=fun z=>K (1,a (truncate hε hε' z.1 z.2))
  have hT:Continuous T:=hK.comp (continuous_const.prodMk (ha.comp (truncate_cont hε hε')))
  have hβ:=Hom.of_map (S:=V) (B:=C₀) (B':=C₁) (H:=T) hT
    (fun z=>hKV _ _ (hV _)) (fun s=>hTail0 _ (truncate_left hε hε' s))
    (fun s=>hTail1 _ (truncate_right hε hε' s))
  exact hα.trans (by simpa [T] using hβ)

variable {b:unitInterval→X}
include hK hK0 hKV hKfix0 hKfix1 in
theorem relative_closed_from_middle
    (ha:Continuous a)(hb:Continuous b)(hVa:∀t,a t∈V)(hVb:∀t,b t∈V)
    (ha0:a 0∈C₀)(ha1:a 1∈C₁)(hb0:b 0∈C₀)(hb1:b 1∈C₁)
    (hTa0:∀t:unitInterval,(t:ℝ)≤ε→K (1,a t)∈C₀)
    (hTa1:∀t:unitInterval,1-ε≤(t:ℝ)→K (1,a t)∈C₁)
    (hTb0:∀t:unitInterval,(t:ℝ)≤ε→K (1,b t)∈C₀)
    (hTb1:∀t:unitInterval,1-ε≤(t:ℝ)→K (1,b t)∈C₁)
    (F:unitInterval×J→X)(hF:Continuous F)(hFV:∀z,F z∈V)
    (hF0:∀t:J,F (0,t)=a ⟨t.val,t.property.1.le,t.property.2.le⟩)
    (hF1:∀t:J,F (1,t)=b ⟨t.val,t.property.1.le,t.property.2.le⟩)
    (hLeft:∀s,K (1,F (s,interiorParam hε hε' 0))∈C₀)
    (hRight:∀s,K (1,F (s,interiorParam hε hε' 1))∈C₁):
    Hom V C₀ C₁ a b:=by
  have haH:=closed_to_middle K hK hK0 hKV hKfix0 hKfix1 hε hε' ha hVa ha0 ha1 hTa0 hTa1
  have hbH:=closed_to_middle K hK hK0 hKV hKfix0 hKfix1 hε hε' hb hVb hb0 hb1 hTb0 hTb1
  let M:unitInterval×unitInterval→X:=fun z=>K (1,F (z.1,interiorParam hε hε' z.2))
  have hM:Continuous M:=hK.comp (continuous_const.prodMk (hF.comp
    (continuous_fst.prodMk ((interior_param_cont hε hε').comp continuous_snd))))
  have hM0:=Hom.of_map (S:=V) (B:=C₀) (B':=C₁) (H:=M) hM
    (fun z=>hKV _ _ (hFV _)) hLeft hRight
  have hMid:Hom V C₀ C₁ (fun t=>K (1,a (truncate hε hε' 1 t)))
      (fun t=>K (1,b (truncate hε hε' 1 t))):=
    by simpa only [M,hF0,hF1,interior_eq_truncate] using hM0
  exact haH.trans (hMid.trans hbH.symm)
end GeneralMultibrot.PrimitiveClosedCrosscutHomotopy
