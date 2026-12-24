import SectorLispWasm.EvalCallBody
import SectorLispWasm.EvalBody
import SectorLispWasm.BindingBody
import SectorLispWasm.ReadBody
import SectorLispWasm.InternBody
import SectorLispWasm.EqTokenBody
import SectorLispWasm.ScanBody
import SectorLispWasm.FieldBody
import SectorLispWasm.PrintBody
import SectorLispWasm.IoBody
import SectorLispWasm.AllocBody
import SectorLispWasm.GuardBody
import SectorLispWasm.EnsureBody
import SectorLispWasm.CopyBody
import SectorLispWasm.CollectBody
import Init.Data.ByteArray.Lemmas

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.Binary
open Wasm

/-- Exact browser interpreter bytes, split only to keep kernel terms small.
SHA-256: 6e3d86aba16af51a2e5a4eee682f5c95b6d51da5c941f755a6473e1dadf63919. -/
private def block0 : ByteArray := ⟨#[0, 97, 115, 109, 1, 0, 0, 0, 1, 48, 9, 96, 1, 127, 1, 127, 96, 0, 1, 127, 96, 1, 127, 0, 96, 4, 127, 127, 127, 127, 0, 96, 2, 127, 127, 0, 96, 3, 127, 127, 127, 0, 96, 0, 0, 96, 2, 127, 127, 1, 127, 96, 3, 127, 127, 127, 1, 127, 2, 102, 5, 10, 115, 101]⟩
private theorem block0_size : block0.size = 64 := by decide +kernel

private def block1 : ByteArray := ⟨#[99, 116, 111, 114, 108, 105, 115, 112, 8, 114, 101, 97, 100, 95, 107, 101, 121, 0, 1, 10, 115, 101, 99, 116, 111, 114, 108, 105, 115, 112, 10, 119, 114, 105, 116, 101, 95, 98, 121, 116, 101, 0, 2, 10, 115, 101, 99, 116, 111, 114, 108, 105, 115, 112, 5, 101, 118, 101, 110, 116, 0, 3, 10, 115]⟩
private theorem block1_size : block1.size = 64 := by decide +kernel

private def block2 : ByteArray := ⟨#[101, 99, 116, 111, 114, 108, 105, 115, 112, 3, 104, 105, 116, 0, 2, 10, 115, 101, 99, 116, 111, 114, 108, 105, 115, 112, 5, 97, 98, 111, 114, 116, 0, 4, 3, 33, 32, 5, 6, 2, 0, 0, 0, 0, 7, 7, 8, 8, 7, 7, 7, 8, 8, 7, 7, 2, 2, 1, 0, 7, 0, 0, 1, 1]⟩
private theorem block2_size : block2.size = 64 := by decide +kernel

private def block3 : ByteArray := ⟨#[7, 7, 7, 8, 1, 4, 4, 1, 112, 0, 0, 5, 5, 1, 1, 1, 128, 16, 6, 68, 12, 127, 0, 65, 0, 11, 127, 1, 65, 0, 11, 127, 1, 65, 222, 3, 11, 127, 1, 65, 192, 132, 61, 11, 127, 1, 65, 0, 11, 127, 1, 65, 192, 132, 61, 11, 127, 1, 65, 128, 128, 2, 11, 127]⟩
private theorem block3_size : block3.size = 64 := by decide +kernel

private def block4 : ByteArray := ⟨#[1, 65, 0, 11, 127, 1, 65, 0, 11, 127, 1, 65, 0, 11, 127, 1, 65, 0, 11, 127, 1, 65, 0, 11, 7, 154, 1, 15, 6, 109, 101, 109, 111, 114, 121, 2, 0, 10, 104, 101, 97, 112, 95, 99, 111, 117, 110, 116, 3, 1, 6, 102, 105, 110, 105, 115, 104, 3, 2, 4, 102, 117, 101, 108]⟩
private theorem block4_size : block4.size = 64 := by decide +kernel

private def block5 : ByteArray := ⟨#[3, 3, 5, 115, 116, 101, 112, 115, 3, 4, 10, 104, 101, 97, 112, 95, 108, 105, 109, 105, 116, 3, 5, 10, 97, 116, 111, 109, 95, 108, 105, 109, 105, 116, 3, 6, 5, 99, 97, 99, 104, 101, 3, 7, 7, 112, 101, 110, 100, 105, 110, 103, 3, 8, 7, 115, 99, 114, 97, 116, 99, 104, 3, 9]⟩
private theorem block5_size : block5.size = 64 := by decide +kernel

private def block6 : ByteArray := ⟨#[11, 115, 116, 97, 116, 105, 99, 95, 104, 105, 116, 115, 3, 10, 12, 100, 121, 110, 97, 109, 105, 99, 95, 104, 105, 116, 115, 3, 11, 3, 114, 117, 110, 0, 36, 4, 114, 101, 97, 100, 0, 31, 8, 101, 118, 97, 108, 117, 97, 116, 101, 0, 22, 10, 217, 17, 32, 15, 0, 32, 0, 69, 4, 64]⟩
private theorem block6_size : block6.size = 64 := by decide +kernel

private def block7 : ByteArray := ⟨#[32, 1, 32, 2, 16, 4, 0, 11, 11, 24, 0, 35, 3, 65, 1, 65, 0, 16, 5, 35, 3, 65, 1, 107, 36, 3, 35, 4, 65, 1, 106, 36, 4, 11, 44, 1, 2, 127, 32, 0, 65, 255, 255, 3, 106, 65, 16, 118, 33, 1, 32, 1, 63, 0, 75, 4, 64, 32, 1, 63, 0, 107, 64, 0]⟩
private theorem block7_size : block7.size = 64 := by decide +kernel

private def block8 : ByteArray := ⟨#[33, 2, 32, 2, 65, 127, 71, 65, 18, 32, 0, 16, 5, 11, 11, 24, 0, 32, 0, 65, 128, 128, 2, 73, 32, 0, 65, 3, 113, 69, 114, 65, 6, 32, 0, 16, 5, 32, 0, 11, 87, 1, 1, 127, 32, 0, 65, 128, 128, 2, 73, 4, 64, 32, 0, 65, 3, 106, 65, 128, 128, 2, 73, 65]⟩
private theorem block8_size : block8.size = 64 := by decide +kernel

private def block9 : ByteArray := ⟨#[5, 32, 0, 16, 5, 32, 0, 47, 1, 0, 16, 8, 26, 32, 0, 47, 1, 2, 16, 8, 26, 32, 0, 15, 11, 32, 0, 16, 8, 26, 32, 0, 65, 128, 128, 2, 107, 65, 2, 118, 33, 1, 32, 1, 35, 1, 73, 65, 4, 32, 1, 16, 5, 65, 128, 128, 4, 32, 1, 65, 8, 108, 106, 11]⟩
private theorem block9_size : block9.size = 64 := by decide +kernel

private def block10 : ByteArray := ⟨#[31, 1, 1, 127, 32, 0, 16, 9, 33, 1, 32, 0, 65, 128, 128, 2, 73, 4, 127, 32, 1, 47, 1, 0, 5, 32, 1, 40, 2, 0, 11, 11, 31, 1, 1, 127, 32, 0, 16, 9, 33, 1, 32, 0, 65, 128, 128, 2, 73, 4, 127, 32, 1, 47, 1, 2, 5, 32, 1, 40, 2, 4, 11, 11]⟩
private theorem block10_size : block10.size = 64 := by decide +kernel

private def block11 : ByteArray := ⟨#[71, 1, 2, 127, 16, 6, 35, 1, 33, 2, 32, 2, 35, 5, 73, 65, 2, 65, 0, 16, 5, 65, 128, 128, 4, 32, 2, 65, 8, 108, 106, 33, 3, 32, 3, 65, 8, 106, 16, 7, 32, 3, 32, 0, 54, 2, 0, 32, 3, 32, 1, 54, 2, 4, 32, 2, 65, 1, 106, 36, 1, 65, 128, 128]⟩
private theorem block11_size : block11.size = 64 := by decide +kernel

private def block12 : ByteArray := ⟨#[2, 32, 2, 65, 4, 108, 106, 11, 89, 1, 4, 127, 16, 6, 32, 1, 65, 10, 65, 0, 16, 5, 32, 1, 65, 128, 128, 2, 79, 65, 11, 65, 0, 16, 5, 32, 1, 16, 10, 33, 2, 32, 1, 16, 11, 33, 3, 32, 2, 65, 128, 128, 2, 79, 65, 12, 65, 0, 16, 5, 32, 2, 16, 10]⟩
private theorem block12_size : block12.size = 64 := by decide +kernel

private def block13 : ByteArray := ⟨#[33, 4, 32, 2, 16, 11, 33, 5, 32, 4, 32, 0, 70, 4, 64, 65, 18, 16, 3, 32, 5, 15, 11, 65, 19, 16, 3, 32, 0, 32, 3, 16, 13, 11, 93, 1, 5, 127, 16, 6, 32, 0, 69, 4, 64, 65, 20, 16, 3, 32, 2, 15, 11, 65, 21, 16, 3, 32, 0, 65, 128, 128, 2, 79]⟩
private theorem block13_size : block13.size = 64 := by decide +kernel

private def block14 : ByteArray := ⟨#[65, 13, 65, 0, 16, 5, 32, 1, 65, 128, 128, 2, 79, 65, 14, 65, 0, 16, 5, 32, 0, 16, 10, 33, 3, 32, 0, 16, 11, 33, 4, 32, 1, 16, 10, 33, 5, 32, 1, 16, 11, 33, 6, 32, 3, 32, 5, 16, 12, 33, 7, 32, 4, 32, 6, 32, 7, 32, 2, 16, 12, 16, 14, 11]⟩
private theorem block14_size : block14.size = 64 := by decide +kernel

private def block15 : ByteArray := ⟨#[138, 1, 1, 5, 127, 16, 6, 32, 2, 65, 128, 128, 2, 73, 4, 64, 65, 22, 16, 3, 32, 2, 15, 11, 32, 2, 65, 128, 128, 2, 107, 65, 2, 118, 33, 3, 32, 3, 32, 0, 73, 4, 64, 65, 23, 16, 3, 32, 2, 15, 11, 65, 24, 16, 3, 32, 3, 32, 1, 73, 65, 16, 65, 0]⟩
private theorem block15_size : block15.size = 64 := by decide +kernel

private def block16 : ByteArray := ⟨#[16, 5, 65, 128, 128, 4, 32, 3, 65, 8, 108, 106, 33, 4, 32, 4, 40, 2, 0, 33, 5, 32, 4, 40, 2, 4, 33, 6, 32, 0, 32, 1, 32, 5, 16, 15, 33, 5, 32, 0, 32, 1, 32, 6, 16, 15, 33, 6, 35, 1, 33, 7, 32, 5, 32, 6, 16, 12, 26, 65, 128, 128, 2, 32]⟩
private theorem block16_size : block16.size = 64 := by decide +kernel

private def block17 : ByteArray := ⟨#[0, 32, 7, 32, 1, 107, 106, 65, 4, 108, 106, 11, 106, 1, 6, 127, 35, 1, 33, 2, 32, 0, 32, 2, 32, 1, 16, 15, 33, 3, 35, 1, 32, 2, 107, 33, 4, 2, 64, 3, 64, 32, 5, 32, 4, 79, 13, 1, 65, 128, 128, 4, 32, 2, 32, 5, 106, 65, 8, 108, 106, 33, 6, 65]⟩
private theorem block17_size : block17.size = 64 := by decide +kernel

private def block18 : ByteArray := ⟨#[128, 128, 4, 32, 0, 32, 5, 106, 65, 8, 108, 106, 33, 7, 32, 7, 32, 6, 40, 2, 0, 54, 2, 0, 32, 7, 32, 6, 40, 2, 4, 54, 2, 4, 32, 5, 65, 1, 106, 33, 5, 12, 0, 11, 11, 32, 0, 32, 4, 106, 36, 1, 32, 3, 11, 57, 1, 4, 127, 16, 6, 32, 0, 69]⟩
private theorem block18_size : block18.size = 64 := by decide +kernel

private def block19 : ByteArray := ⟨#[4, 64, 65, 5, 16, 3, 65, 0, 15, 11, 65, 6, 16, 3, 32, 0, 16, 10, 33, 2, 32, 0, 16, 11, 33, 3, 32, 2, 32, 1, 16, 22, 33, 4, 32, 3, 32, 1, 16, 17, 33, 5, 32, 4, 32, 5, 16, 12, 11, 87, 1, 4, 127, 16, 6, 32, 0, 65, 15, 65, 0, 16, 5, 32]⟩
private theorem block19_size : block19.size = 64 := by decide +kernel

private def block20 : ByteArray := ⟨#[0, 16, 10, 33, 2, 32, 0, 16, 11, 26, 32, 2, 16, 10, 33, 3, 32, 2, 16, 11, 26, 32, 3, 32, 1, 16, 22, 33, 4, 32, 0, 16, 10, 33, 2, 32, 0, 16, 11, 33, 5, 32, 4, 69, 4, 64, 65, 8, 16, 3, 32, 5, 32, 1, 16, 18, 15, 11, 65, 7, 16, 3, 32, 2]⟩
private theorem block20_size : block20.size = 64 := by decide +kernel

private def block21 : ByteArray := ⟨#[16, 11, 16, 10, 32, 1, 16, 22, 11, 151, 2, 1, 7, 127, 16, 6, 32, 0, 65, 128, 128, 2, 79, 4, 64, 65, 9, 16, 3, 32, 0, 16, 10, 26, 32, 0, 16, 11, 33, 3, 32, 3, 16, 10, 33, 4, 32, 3, 16, 11, 26, 32, 4, 32, 1, 32, 2, 16, 14, 33, 5, 32, 3, 16]⟩
private theorem block21_size : block21.size = 64 := by decide +kernel

private def block22 : ByteArray := ⟨#[11, 16, 10, 32, 5, 16, 22, 15, 11, 32, 0, 65, 50, 75, 4, 64, 65, 10, 16, 3, 32, 0, 32, 2, 16, 13, 32, 1, 32, 2, 16, 19, 15, 11, 32, 1, 16, 10, 33, 6, 32, 1, 16, 11, 33, 7, 32, 0, 65, 50, 70, 4, 64, 65, 13, 16, 3, 32, 6, 65, 128, 128, 2, 73]⟩
private theorem block22_size : block22.size = 64 := by decide +kernel

private def block23 : ByteArray := ⟨#[4, 127, 65, 4, 5, 65, 0, 11, 15, 11, 32, 0, 65, 23, 70, 4, 64, 65, 16, 16, 3, 16, 31, 15, 11, 32, 0, 65, 28, 70, 4, 64, 65, 17, 16, 3, 65, 28, 32, 2, 65, 255, 255, 3, 113, 65, 16, 116, 114, 33, 9, 32, 1, 69, 4, 64, 32, 9, 65, 13, 16, 32, 33, 9]⟩
private theorem block23_size : block23.size = 64 := by decide +kernel

private def block24 : ByteArray := ⟨#[11, 32, 6, 32, 9, 16, 34, 65, 255, 255, 3, 113, 16, 8, 15, 11, 32, 0, 65, 34, 70, 4, 64, 65, 14, 16, 3, 32, 6, 16, 10, 15, 11, 32, 0, 65, 42, 73, 4, 64, 65, 15, 16, 3, 32, 6, 16, 11, 15, 11, 32, 7, 16, 10, 33, 8, 32, 7, 16, 11, 26, 32, 0, 65]⟩
private theorem block24_size : block24.size = 64 := by decide +kernel

private def block25 : ByteArray := ⟨#[42, 70, 4, 64, 65, 12, 16, 3, 32, 6, 32, 8, 16, 12, 15, 11, 65, 11, 16, 3, 32, 6, 32, 8, 70, 4, 127, 65, 4, 5, 65, 0, 11, 11, 36, 1, 3, 127, 65, 4, 16, 3, 35, 1, 33, 3, 32, 1, 32, 2, 16, 17, 33, 4, 32, 0, 32, 4, 32, 2, 16, 19, 33, 5]⟩
private theorem block25_size : block25.size = 64 := by decide +kernel

private def block26 : ByteArray := ⟨#[32, 3, 32, 5, 16, 16, 11, 67, 1, 2, 127, 35, 11, 65, 1, 106, 36, 11, 32, 0, 16, 10, 33, 2, 32, 0, 16, 11, 33, 3, 32, 2, 65, 12, 70, 4, 64, 65, 2, 16, 3, 32, 3, 16, 10, 15, 11, 32, 2, 65, 18, 70, 4, 64, 65, 3, 16, 3, 32, 3, 32, 1, 16, 18]⟩
private theorem block26_size : block26.size = 64 := by decide +kernel

private def block27 : ByteArray := ⟨#[15, 11, 32, 2, 32, 3, 32, 1, 16, 20, 11, 79, 1, 1, 127, 16, 6, 32, 0, 69, 4, 64, 65, 0, 16, 3, 65, 0, 15, 11, 32, 0, 65, 128, 128, 2, 73, 4, 64, 65, 1, 16, 3, 32, 0, 32, 1, 16, 13, 15, 11, 32, 0, 16, 9, 26, 32, 0, 65, 128, 128, 2, 107, 65]⟩
private theorem block27_size : block27.size = 64 := by decide +kernel

private def block28 : ByteArray := ⟨#[2, 118, 33, 2, 32, 2, 35, 0, 73, 4, 64, 32, 1, 32, 2, 17, 0, 0, 15, 11, 32, 0, 32, 1, 16, 21, 11, 16, 0, 32, 0, 16, 1, 65, 1, 32, 0, 65, 0, 65, 2, 16, 2, 11, 35, 0, 32, 0, 65, 13, 70, 4, 64, 65, 38, 16, 3, 5, 65, 39, 16, 3, 11, 32]⟩
private theorem block28_size : block28.size = 64 := by decide +kernel

private def block29 : ByteArray := ⟨#[0, 16, 23, 32, 0, 65, 13, 70, 4, 64, 65, 10, 16, 23, 11, 11, 62, 1, 1, 127, 16, 0, 33, 0, 32, 0, 65, 0, 78, 65, 7, 65, 0, 16, 5, 32, 0, 65, 255, 0, 77, 65, 8, 65, 0, 16, 5, 32, 0, 36, 7, 65, 0, 32, 0, 65, 0, 65, 0, 16, 2, 32, 0, 16]⟩
private theorem block29_size : block29.size = 64 := by decide +kernel

private def block30 : ByteArray := ⟨#[24, 32, 0, 65, 13, 70, 4, 127, 65, 10, 5, 32, 0, 11, 11, 107, 1, 2, 127, 16, 6, 35, 8, 33, 1, 32, 1, 65, 32, 75, 4, 64, 35, 9, 32, 0, 106, 65, 1, 106, 16, 7, 35, 9, 32, 0, 106, 32, 1, 58, 0, 0, 32, 0, 65, 1, 106, 33, 0, 11, 16, 25, 33, 2]⟩
private theorem block30_size : block30.size = 64 := by decide +kernel

private def block31 : ByteArray := ⟨#[32, 2, 36, 8, 32, 1, 65, 32, 77, 4, 64, 65, 25, 16, 3, 32, 0, 16, 26, 15, 11, 32, 2, 65, 41, 75, 32, 1, 65, 41, 75, 113, 4, 64, 65, 26, 16, 3, 32, 0, 16, 26, 15, 11, 65, 27, 16, 3, 32, 0, 65, 9, 65, 0, 16, 5, 32, 0, 11, 81, 1, 1, 127, 32]⟩
private theorem block31_size : block31.size = 64 := by decide +kernel

private def block32 : ByteArray := ⟨#[0, 32, 1, 106, 65, 128, 128, 2, 79, 4, 64, 65, 0, 15, 11, 32, 0, 32, 1, 106, 45, 0, 0, 4, 64, 65, 0, 15, 11, 2, 64, 3, 64, 32, 2, 32, 1, 79, 13, 1, 32, 0, 32, 2, 106, 45, 0, 0, 35, 9, 32, 2, 106, 45, 0, 0, 71, 4, 64, 65, 0, 15, 11, 32]⟩
private theorem block32_size : block32.size = 64 := by decide +kernel

private def block33 : ByteArray := ⟨#[2, 65, 1, 106, 33, 2, 12, 0, 11, 11, 65, 1, 11, 225, 1, 1, 3, 127, 32, 0, 65, 1, 106, 36, 7, 2, 64, 3, 64, 32, 1, 65, 12, 79, 13, 1, 65, 128, 128, 2, 32, 1, 65, 4, 108, 106, 40, 2, 0, 33, 2, 32, 2, 32, 0, 16, 27, 4, 64, 65, 32, 16, 3, 32]⟩
private theorem block33_size : block33.size = 64 := by decide +kernel

private def block34 : ByteArray := ⟨#[2, 15, 11, 32, 1, 65, 1, 106, 33, 1, 12, 0, 11, 11, 65, 222, 3, 33, 2, 2, 64, 3, 64, 32, 2, 35, 2, 79, 13, 1, 32, 2, 32, 0, 16, 27, 4, 64, 65, 32, 16, 3, 32, 2, 15, 11, 2, 64, 3, 64, 32, 2, 45, 0, 0, 69, 13, 1, 32, 2, 65, 1, 106, 33]⟩
private theorem block34_size : block34.size = 64 := by decide +kernel

private def block35 : ByteArray := ⟨#[2, 12, 0, 11, 11, 32, 2, 65, 1, 106, 33, 2, 12, 0, 11, 11, 65, 33, 16, 3, 35, 2, 33, 2, 32, 2, 32, 0, 106, 65, 1, 106, 33, 3, 32, 3, 35, 6, 77, 32, 3, 65, 128, 128, 2, 77, 113, 65, 3, 65, 0, 16, 5, 65, 0, 33, 1, 2, 64, 3, 64, 32, 1, 32]⟩
private theorem block35_size : block35.size = 64 := by decide +kernel

private def block36 : ByteArray := ⟨#[0, 79, 13, 1, 32, 2, 32, 1, 106, 35, 9, 32, 1, 106, 45, 0, 0, 58, 0, 0, 32, 1, 65, 1, 106, 33, 1, 12, 0, 11, 11, 32, 2, 32, 0, 106, 65, 0, 58, 0, 0, 32, 3, 36, 2, 32, 2, 11, 36, 0, 16, 6, 32, 0, 65, 1, 70, 35, 9, 45, 0, 0, 65, 40]⟩
private theorem block36_size : block36.size = 64 := by decide +kernel

private def block37 : ByteArray := ⟨#[70, 113, 4, 64, 65, 29, 16, 3, 16, 30, 15, 11, 65, 28, 16, 3, 32, 0, 16, 28, 11, 56, 1, 3, 127, 16, 6, 65, 0, 16, 26, 33, 0, 32, 0, 65, 1, 70, 35, 9, 45, 0, 0, 65, 41, 70, 113, 4, 64, 65, 30, 16, 3, 65, 0, 15, 11, 65, 31, 16, 3, 32, 0, 16]⟩
private theorem block37_size : block37.size = 64 := by decide +kernel

private def block38 : ByteArray := ⟨#[29, 33, 1, 16, 30, 33, 2, 32, 1, 32, 2, 16, 12, 11, 16, 0, 35, 7, 65, 255, 1, 113, 36, 8, 65, 0, 16, 26, 16, 29, 11, 32, 0, 32, 1, 16, 24, 32, 0, 65, 16, 118, 65, 128, 28, 32, 1, 65, 13, 70, 4, 127, 65, 10, 5, 32, 1, 11, 106, 65, 16, 116, 114, 11]⟩
private theorem block38_size : block38.size = 64 := by decide +kernel

private def block39 : ByteArray := ⟨#[52, 1, 1, 127, 16, 6, 32, 0, 65, 128, 128, 2, 73, 65, 17, 65, 0, 16, 5, 32, 0, 45, 0, 0, 33, 2, 32, 2, 69, 4, 64, 32, 1, 65, 128, 126, 113, 15, 11, 32, 0, 65, 1, 106, 32, 1, 32, 2, 16, 32, 16, 33, 11, 33, 0, 16, 6, 32, 0, 65, 128, 128, 2, 73]⟩
private theorem block39_size : block39.size = 64 := by decide +kernel

private def block40 : ByteArray := ⟨#[4, 64, 65, 34, 16, 3, 32, 0, 32, 1, 16, 33, 15, 11, 32, 0, 65, 40, 32, 1, 16, 35, 11, 89, 1, 3, 127, 16, 6, 32, 0, 16, 10, 33, 3, 32, 0, 16, 11, 33, 4, 32, 3, 32, 2, 32, 1, 16, 32, 16, 34, 33, 5, 32, 4, 65, 128, 128, 2, 79, 4, 64, 65, 36]⟩
private theorem block40_size : block40.size = 64 := by decide +kernel

private def block41 : ByteArray := ⟨#[16, 3, 32, 4, 65, 32, 32, 5, 16, 35, 15, 11, 32, 4, 69, 4, 64, 65, 35, 16, 3, 32, 5, 65, 41, 16, 32, 15, 11, 65, 37, 16, 3, 32, 4, 32, 5, 65, 249, 1, 16, 32, 16, 34, 65, 41, 16, 32, 11, 31, 0, 65, 128, 128, 4, 65, 8, 35, 5, 35, 0, 75, 4, 127]⟩
private theorem block41_size : block41.size = 64 := by decide +kernel

private def block42 : ByteArray := ⟨#[35, 5, 5, 35, 0, 11, 108, 106, 36, 9, 65, 0, 65, 0, 16, 22, 11, 11, 163, 4, 3, 0, 65, 0, 11, 222, 3, 78, 73, 76, 0, 84, 0, 234, 55, 0, 192, 7, 0, 81, 85, 79, 84, 69, 0, 67, 79, 78, 68, 0, 82, 69, 65, 68, 0, 80, 82, 73, 78, 84, 0, 67, 65, 82]⟩
private theorem block42_size : block42.size = 64 := by decide +kernel

private def block43 : ByteArray := ⟨#[0, 67, 68, 82, 0, 67, 79, 78, 83, 0, 69, 81, 0, 65, 84, 79, 77, 0, 188, 0, 128, 14, 31, 14, 7, 14, 23, 187, 2, 0, 137, 225, 176, 13, 232, 75, 0, 232, 105, 0, 232, 73, 1, 150, 232, 86, 0, 235, 237, 137, 207, 136, 208, 60, 32, 118, 2, 170, 150, 49, 192, 205, 22, 137]⟩
private theorem block43_size : block43.size = 64 := by decide +kernel

private def block44 : ByteArray := ⟨#[197, 232, 44, 0, 60, 32, 118, 235, 60, 41, 118, 5, 128, 250, 41, 119, 226, 136, 61, 150, 195, 176, 40, 255, 48, 139, 52, 232, 36, 0, 176, 32, 94, 133, 246, 120, 242, 116, 5, 176, 249, 232, 22, 0, 176, 46, 52, 7, 180, 14, 205, 16, 60, 13, 116, 246, 146, 195, 135, 254, 133, 255, 117, 5]⟩
private theorem block44_size : block44.size = 64 := by decide +kernel

private def block45 : ByteArray := ⟨#[176, 13, 232, 235, 255, 133, 246, 120, 204, 172, 132, 192, 117, 244, 195, 137, 234, 232, 157, 255, 60, 40, 116, 99, 81, 137, 253, 41, 205, 69, 49, 255, 94, 86, 137, 233, 137, 248, 56, 61, 116, 12, 243, 166, 116, 10, 79, 49, 192, 174, 117, 253, 235, 234, 243, 164, 89, 195, 133, 255, 116, 22, 255, 49]⟩
private theorem block45_size : block45.size = 64 := by decide +kernel

private def block46 : ByteArray := ⟨#[139, 5, 232, 175, 0, 95, 80, 232, 240, 255, 95, 135, 249, 137, 13, 137, 1, 141, 77, 4, 151, 195, 61, 50, 0, 119, 73, 139, 60, 116, 107, 60, 28, 116, 151, 60, 23, 116, 168, 60, 34, 116, 113, 60, 42, 114, 108, 139, 48, 173, 116, 215, 49, 248, 117, 86, 176, 4, 195, 232, 51, 255, 60, 41]⟩
private theorem block46_size : block46.size = 64 := by decide +kernel

private def block47 : ByteArray := ⟨#[116, 76, 232, 143, 255, 80, 232, 242, 255, 235, 191, 57, 215, 114, 197, 255, 49, 139, 61, 232, 245, 255, 95, 80, 232, 240, 255, 95, 232, 172, 255, 41, 240, 1, 208, 195, 86, 232, 41, 0, 94, 133, 192, 121, 169, 151, 139, 57, 87, 139, 61, 133, 255, 116, 56, 173, 255, 49, 139, 61, 139, 52, 232, 138]⟩
private theorem block47_size : block47.size = 64 := by decide +kernel

private def block48 : ByteArray := ⟨#[255, 151, 146, 232, 133, 255, 146, 95, 235, 233, 133, 255, 121, 170, 49, 192, 195, 137, 214, 139, 60, 139, 48, 175, 117, 249, 60, 175, 139, 5, 195, 139, 57, 87, 139, 53, 173, 232, 12, 0, 95, 133, 192, 116, 242, 255, 53, 95, 139, 57, 139, 5, 133, 192, 116, 55, 121, 215, 150, 173, 61, 12, 0, 139]⟩
private theorem block48_size : block48.size = 64 := by decide +kernel

private def block49 : ByteArray := ⟨#[60, 116, 217, 61, 18, 0, 116, 217, 82, 81, 80, 232, 44, 255, 150, 88, 232, 150, 255, 144, 144, 144, 144, 144, 144, 0, 210, 90, 137, 206, 151, 232, 105, 255, 137, 215, 0, 210, 41, 241, 60, 0, 243, 164, 137, 249, 90, 195, 206, 0, 76, 65, 77, 66, 68, 65, 0, 0, 65, 128, 128, 2, 11, 48]⟩
private theorem block49_size : block49.size = 64 := by decide +kernel

private def block50 : ByteArray := ⟨#[0, 0, 0, 0, 4, 0, 0, 0, 12, 0, 0, 0, 18, 0, 0, 0, 23, 0, 0, 0, 28, 0, 0, 0, 34, 0, 0, 0, 38, 0, 0, 0, 42, 0, 0, 0, 47, 0, 0, 0, 50, 0, 0, 0, 215, 1, 0, 0, 0, 65, 128, 128, 4, 11, 0, 0, 202, 10, 4, 110, 97, 109, 101, 1]⟩
private theorem block50_size : block50.size = 64 := by decide +kernel

private def block51 : ByteArray := ⟨#[198, 2, 36, 0, 13, 114, 101, 97, 100, 95, 107, 101, 121, 95, 104, 111, 115, 116, 1, 10, 119, 114, 105, 116, 101, 95, 98, 121, 116, 101, 2, 5, 101, 118, 101, 110, 116, 3, 3, 104, 105, 116, 4, 5, 97, 98, 111, 114, 116, 5, 7, 114, 101, 113, 117, 105, 114, 101, 6, 4, 116, 105, 99, 107]⟩
private theorem block51_size : block51.size = 64 := by decide +kernel

private def block52 : ByteArray := ⟨#[7, 6, 101, 110, 115, 117, 114, 101, 8, 6, 100, 101, 99, 111, 100, 101, 9, 4, 97, 100, 100, 114, 10, 3, 99, 97, 114, 11, 3, 99, 100, 114, 12, 5, 97, 108, 108, 111, 99, 13, 5, 97, 115, 115, 111, 99, 14, 7, 112, 97, 105, 114, 108, 105, 115, 15, 4, 99, 111, 112, 121, 16, 7, 99]⟩
private theorem block52_size : block52.size = 64 := by decide +kernel

private def block53 : ByteArray := ⟨#[111, 108, 108, 101, 99, 116, 17, 5, 101, 118, 108, 105, 115, 18, 5, 101, 118, 99, 111, 110, 19, 5, 97, 112, 112, 108, 121, 20, 11, 97, 112, 112, 108, 105, 99, 97, 116, 105, 111, 110, 21, 12, 101, 118, 97, 108, 95, 100, 121, 110, 97, 109, 105, 99, 22, 4, 101, 118, 97, 108, 23, 9, 101, 109]⟩
private theorem block53_size : block53.size = 64 := by decide +kernel

private def block54 : ByteArray := ⟨#[105, 116, 95, 98, 121, 116, 101, 24, 14, 101, 109, 105, 116, 95, 99, 104, 97, 114, 97, 99, 116, 101, 114, 25, 8, 114, 101, 97, 100, 95, 107, 101, 121, 26, 4, 115, 99, 97, 110, 27, 8, 101, 113, 95, 116, 111, 107, 101, 110, 28, 6, 105, 110, 116, 101, 114, 110, 29, 11, 114, 101, 97, 100, 95]⟩
private theorem block54_size : block54.size = 64 := by decide +kernel

private def block55 : ByteArray := ⟨#[111, 98, 106, 101, 99, 116, 30, 9, 114, 101, 97, 100, 95, 108, 105, 115, 116, 31, 10, 114, 101, 97, 100, 95, 118, 97, 108, 117, 101, 32, 3, 112, 117, 116, 33, 10, 112, 114, 105, 110, 116, 95, 110, 97, 109, 101, 34, 12, 112, 114, 105, 110, 116, 95, 111, 98, 106, 101, 99, 116, 35, 10, 112, 114]⟩
private theorem block55_size : block55.size = 64 := by decide +kernel

private def block56 : ByteArray := ⟨#[105, 110, 116, 95, 108, 105, 115, 116, 2, 248, 5, 29, 5, 3, 0, 2, 111, 107, 1, 4, 99, 111, 100, 101, 2, 6, 100, 101, 116, 97, 105, 108, 7, 3, 0, 3, 101, 110, 100, 1, 5, 112, 97, 103, 101, 115, 2, 5, 103, 114, 111, 119, 110, 8, 1, 0, 1, 112, 9, 2, 0, 1, 112, 1]⟩
private theorem block56_size : block56.size = 64 := by decide +kernel

private def block57 : ByteArray := ⟨#[5, 105, 110, 100, 101, 120, 10, 2, 0, 1, 112, 1, 1, 97, 11, 2, 0, 1, 112, 1, 1, 97, 12, 4, 0, 1, 112, 1, 1, 113, 2, 5, 105, 110, 100, 101, 120, 3, 1, 97, 13, 6, 0, 4, 110, 97, 109, 101, 1, 3, 101, 110, 118, 2, 7, 98, 105, 110, 100, 105, 110, 103, 3, 4]⟩
private theorem block57_size : block57.size = 64 := by decide +kernel

private def block58 : ByteArray := ⟨#[116, 97, 105, 108, 4, 3, 107, 101, 121, 5, 5, 118, 97, 108, 117, 101, 14, 8, 0, 10, 112, 97, 114, 97, 109, 101, 116, 101, 114, 115, 1, 6, 118, 97, 108, 117, 101, 115, 2, 3, 101, 110, 118, 3, 4, 110, 97, 109, 101, 4, 5, 114, 101, 115, 116, 112, 5, 5, 118, 97, 108, 117, 101, 6]⟩
private theorem block58_size : block58.size = 64 := by decide +kernel

private def block59 : ByteArray := ⟨#[5, 114, 101, 115, 116, 118, 7, 7, 98, 105, 110, 100, 105, 110, 103, 15, 8, 0, 4, 109, 97, 114, 107, 1, 4, 98, 97, 115, 101, 2, 1, 112, 3, 5, 105, 110, 100, 101, 120, 4, 1, 97, 5, 4, 104, 101, 97, 100, 6, 4, 116, 97, 105, 108, 7, 3, 110, 101, 119, 16, 8, 0, 4, 109]⟩
private theorem block59_size : block59.size = 64 := by decide +kernel

private def block60 : ByteArray := ⟨#[97, 114, 107, 1, 1, 112, 2, 4, 98, 97, 115, 101, 3, 4, 114, 111, 111, 116, 4, 5, 99, 111, 117, 110, 116, 5, 1, 105, 6, 4, 102, 114, 111, 109, 7, 2, 116, 111, 17, 6, 0, 4, 97, 114, 103, 115, 1, 3, 101, 110, 118, 2, 10, 101, 120, 112, 114, 101, 115, 115, 105, 111, 110, 3]⟩
private theorem block60_size : block60.size = 64 := by decide +kernel

private def block61 : ByteArray := ⟨#[10, 115, 97, 118, 101, 100, 95, 116, 97, 105, 108, 4, 4, 104, 101, 97, 100, 5, 4, 116, 97, 105, 108, 18, 6, 0, 7, 99, 108, 97, 117, 115, 101, 115, 1, 3, 101, 110, 118, 2, 6, 99, 108, 97, 117, 115, 101, 3, 4, 116, 101, 115, 116, 4, 9, 112, 114, 101, 100, 105, 99, 97, 116, 101]⟩
private theorem block61_size : block61.size = 64 := by decide +kernel

private def block62 : ByteArray := ⟨#[5, 4, 116, 97, 105, 108, 19, 10, 0, 2, 102, 110, 1, 4, 97, 114, 103, 115, 2, 3, 101, 110, 118, 3, 7, 102, 110, 95, 116, 97, 105, 108, 4, 10, 112, 97, 114, 97, 109, 101, 116, 101, 114, 115, 5, 8, 101, 120, 116, 101, 110, 100, 101, 100, 6, 1, 112, 7, 4, 116, 97, 105, 108, 8]⟩
private theorem block62_size : block62.size = 64 := by decide +kernel

private def block63 : ByteArray := ⟨#[1, 113, 9, 9, 114, 101, 103, 105, 115, 116, 101, 114, 115, 20, 6, 0, 2, 102, 110, 1, 4, 97, 114, 103, 115, 2, 3, 101, 110, 118, 3, 4, 109, 97, 114, 107, 4, 6, 118, 97, 108, 117, 101, 115, 5, 6, 114, 101, 115, 117, 108, 116, 21, 4, 0, 1, 112, 1, 3, 101, 110, 118, 2, 2]⟩
private theorem block63_size : block63.size = 64 := by decide +kernel

private def block64 : ByteArray := ⟨#[102, 110, 3, 4, 97, 114, 103, 115, 22, 3, 0, 1, 112, 1, 3, 101, 110, 118, 2, 5, 105, 110, 100, 101, 120, 23, 1, 0, 4, 98, 121, 116, 101, 24, 1, 0, 4, 98, 121, 116, 101, 25, 1, 0, 3, 107, 101, 121, 26, 3, 0, 6, 108, 101, 110, 103, 116, 104, 1, 3, 111, 108, 100, 2]⟩
private theorem block64_size : block64.size = 64 := by decide +kernel

private def block65 : ByteArray := ⟨#[3, 107, 101, 121, 27, 3, 0, 6, 111, 102, 102, 115, 101, 116, 1, 6, 108, 101, 110, 103, 116, 104, 2, 1, 105, 28, 4, 0, 6, 108, 101, 110, 103, 116, 104, 1, 1, 105, 2, 6, 111, 102, 102, 115, 101, 116, 3, 3, 101, 110, 100, 29, 1, 0, 6, 108, 101, 110, 103, 116, 104, 30, 3, 0]⟩
private theorem block65_size : block65.size = 64 := by decide +kernel

private def block66 : ByteArray := ⟨#[6, 108, 101, 110, 103, 116, 104, 1, 4, 104, 101, 97, 100, 2, 4, 116, 97, 105, 108, 32, 2, 0, 9, 114, 101, 103, 105, 115, 116, 101, 114, 115, 1, 4, 98, 121, 116, 101, 33, 3, 0, 6, 111, 102, 102, 115, 101, 116, 1, 9, 114, 101, 103, 105, 115, 116, 101, 114, 115, 2, 4, 98, 121, 116]⟩
private theorem block66_size : block66.size = 64 := by decide +kernel

private def block67 : ByteArray := ⟨#[101, 34, 2, 0, 1, 112, 1, 9, 114, 101, 103, 105, 115, 116, 101, 114, 115, 35, 6, 0, 1, 112, 1, 6, 109, 97, 114, 107, 101, 114, 2, 9, 114, 101, 103, 105, 115, 116, 101, 114, 115, 3, 4, 104, 101, 97, 100, 4, 10, 115, 97, 118, 101, 100, 95, 116, 97, 105, 108, 5, 6, 109, 105, 100]⟩
private theorem block67_size : block67.size = 64 := by decide +kernel

private def block68 : ByteArray := ⟨#[100, 108, 101, 3, 114, 3, 16, 2, 0, 4, 100, 111, 110, 101, 1, 4, 109, 111, 118, 101, 27, 2, 2, 4, 100, 111, 110, 101, 3, 7, 99, 111, 109, 112, 97, 114, 101, 28, 8, 0, 13, 98, 117, 105, 108, 116, 105, 110, 115, 95, 100, 111, 110, 101, 1, 8, 98, 117, 105, 108, 116, 105, 110, 115]⟩
private theorem block68_size : block68.size = 64 := by decide +kernel

private def block69 : ByteArray := ⟨#[3, 10, 110, 97, 109, 101, 115, 95, 100, 111, 110, 101, 4, 5, 110, 97, 109, 101, 115, 6, 3, 110, 117, 108, 7, 7, 97, 100, 118, 97, 110, 99, 101, 8, 9, 99, 111, 112, 121, 95, 100, 111, 110, 101, 9, 9, 99, 111, 112, 121, 95, 110, 97, 109, 101, 4, 12, 1, 0, 9, 110, 111, 100, 101]⟩
private theorem block69_size : block69.size = 64 := by decide +kernel

private def block70 : ByteArray := ⟨#[95, 116, 121, 112, 101, 7, 125, 12, 0, 13, 105, 110, 105, 116, 105, 97, 108, 95, 99, 111, 117, 110, 116, 1, 10, 104, 101, 97, 112, 95, 99, 111, 117, 110, 116, 2, 6, 102, 105, 110, 105, 115, 104, 3, 4, 102, 117, 101, 108, 4, 5, 115, 116, 101, 112, 115, 5, 10, 104, 101, 97, 112, 95, 108]⟩
private theorem block70_size : block70.size = 64 := by decide +kernel

private def block71 : ByteArray := ⟨#[105, 109, 105, 116, 6, 10, 97, 116, 111, 109, 95, 108, 105, 109, 105, 116, 7, 5, 99, 97, 99, 104, 101, 8, 7, 112, 101, 110, 100, 105, 110, 103, 9, 7, 115, 99, 114, 97, 116, 99, 104, 10, 11, 115, 116, 97, 116, 105, 99, 95, 104, 105, 116, 115, 11, 12, 100, 121, 110, 97, 109, 105, 99, 95]⟩
private theorem block71_size : block71.size = 64 := by decide +kernel

private def block72 : ByteArray := ⟨#[104, 105, 116, 115]⟩
private theorem block72_size : block72.size = 4 := by decide +kernel

def bytes : ByteArray :=
  block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45 ++ block46 ++ block47 ++ block48 ++ block49 ++ block50 ++ block51 ++ block52 ++ block53 ++ block54 ++ block55 ++ block56 ++ block57 ++ block58 ++ block59 ++ block60 ++ block61 ++ block62 ++ block63 ++ block64 ++ block65 ++ block66 ++ block67 ++ block68 ++ block69 ++ block70 ++ block71 ++ block72

theorem byte_count : bytes.size = 4612 := by
  simp only [bytes, ByteArray.size_append, block0_size, block1_size, block2_size, block3_size, block4_size, block5_size, block6_size, block7_size, block8_size, block9_size, block10_size, block11_size, block12_size, block13_size, block14_size, block15_size, block16_size, block17_size, block18_size, block19_size, block20_size, block21_size, block22_size, block23_size, block24_size, block25_size, block26_size, block27_size, block28_size, block29_size, block30_size, block31_size, block32_size, block33_size, block34_size, block35_size, block36_size, block37_size, block38_size, block39_size, block40_size, block41_size, block42_size, block43_size, block44_size, block45_size, block46_size, block47_size, block48_size, block49_size, block50_size, block51_size, block52_size, block53_size, block54_size, block55_size, block56_size, block57_size, block58_size, block59_size, block60_size, block61_size, block62_size, block63_size, block64_size, block65_size, block66_size, block67_size, block68_size, block69_size, block70_size, block71_size, block72_size]

private theorem extract_after_size (b : ByteArray) (i j : Nat) (h : b.size ≤ i) :
    b.extract i j = ByteArray.empty :=
  ByteArray.extract_eq_empty_iff.mpr (Nat.le_trans (Nat.min_le_right _ _) h)

private theorem extract_full (b : ByteArray) (j : Nat) (h : b.size ≤ j) :
    b.extract 0 j = b := by
  simpa only [Nat.max_eq_left h] using (ByteArray.extract_zero_max_size (a := b) (i := j))

/-- Exact correspondence of alloc's length-delimited bytes to the shipped interpreter. -/
theorem alloc_slice : bytes.extract 704 776 = AllocBody.bytes := by
  have small : block11 ++ block12.extract 0 8 = AllocBody.bytes := by decide +kernel
  rw [← small]
  simp [bytes, ByteArray.extract_append, ByteArray.size_append,
    block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,
    extract_after_size, extract_full]

/-- The actual shipped alloc bytes decode to the explicitly listed Wasm instructions. -/
theorem alloc_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 704 776).toByteSlice =
      .ok (#[ (2, ValueType.i32) ], AllocBody.body) := by
  rw [alloc_slice]
  exact AllocBody.decoded

/-- Certified binary window for the concrete require function. -/
theorem require_slice : bytes.extract 441 457 = GuardBody.requireBytes := by
  have small : block6.extract 57 73 ++ block7.extract 0 9 = GuardBody.requireBytes := by decide +kernel
  rw [← small]
  simp [bytes, ByteArray.extract_append, ByteArray.size_append,
    block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,
    extract_after_size]

theorem require_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 441 457).toByteSlice = .ok (#[],GuardBody.requireBody) := by
  rw [require_slice]
  exact GuardBody.require_decoded

/-- Certified binary window for the concrete tick function. -/
theorem tick_slice : bytes.extract 457 482 = GuardBody.tickBytes := by
  have small : block7.extract 9 34 = GuardBody.tickBytes := by decide +kernel
  rw [← small]
  simp [bytes, ByteArray.extract_append, ByteArray.size_append,
    block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,
    extract_after_size]

theorem tick_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 457 482).toByteSlice = .ok (#[],GuardBody.tickBody) := by
  rw [tick_slice]
  exact GuardBody.tick_decoded

/-- Exact ensure function window in the shipped interpreter. -/
theorem ensure_slice : bytes.extract 482 527 = EnsureBody.bytes := by
  have small : block7.extract 34 79 ++ block8.extract 0 15 = EnsureBody.bytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,
    block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem ensure_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 482 527).toByteSlice = .ok (#[ (2,ValueType.i32) ],EnsureBody.body) := by
  rw [ensure_slice]
  exact EnsureBody.decoded

/-- Exact original copy function window in the shipped interpreter. -/
theorem copy_slice : bytes.extract 960 1100 = CopyBody.bytes := by
  have small : block15.extract 0 140 ++ block16.extract 0 76 ++ block17.extract 0 12 = CopyBody.bytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem copy_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 960 1100).toByteSlice = .ok (#[ (5,ValueType.i32) ],CopyBody.body) := by
  rw [copy_slice]
  exact CopyBody.decoded

/-- Exact original collect function window in the shipped interpreter. -/
theorem collect_slice : bytes.extract 1100 1207 = CollectBody.bytes := by
  have small : block17.extract 12 119 ++ block18.extract 0 55 = CollectBody.bytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem collect_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 1100 1207).toByteSlice = .ok (#[ (6,ValueType.i32) ],CollectBody.body) := by
  rw [collect_slice]
  exact CollectBody.decoded


theorem emitByte_slice : bytes.extract 1819 1836 = IoBody.emitByteBytes := by
  have small : block28.extract 27 44 = IoBody.emitByteBytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem emitByte_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 1819 1836).toByteSlice = .ok (#[],IoBody.emitByte) := by
  rw [emitByte_slice]
  exact IoBody.emitByte_decoded

theorem emitCharacter_slice : bytes.extract 1836 1872 = IoBody.emitCharacterBytes := by
  have small : block28.extract 44 80 ++ block29.extract 0 16 = IoBody.emitCharacterBytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem emitCharacter_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 1836 1872).toByteSlice = .ok (#[],IoBody.emitCharacter) := by
  rw [emitCharacter_slice]
  exact IoBody.emitCharacter_decoded

theorem readValue_slice : bytes.extract 2446 2463 = ReadBody.valueBytes := by
  have small : block38.extract 14 31 = ReadBody.valueBytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem readValue_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 2446 2463).toByteSlice = .ok (#[],ReadBody.valueBody) := by
  rw [readValue_slice]
  exact ReadBody.value_decoded

theorem readList_slice : bytes.extract 2389 2446 = ReadBody.listBytes := by
  have small : block37.extract 21 78 ++ block38.extract 0 14 = ReadBody.listBytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem readList_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 2389 2446).toByteSlice = .ok (#[ (3,ValueType.i32) ],ReadBody.listBody) := by
  rw [readList_slice]
  exact ReadBody.list_decoded

theorem readObject_slice : bytes.extract 2352 2389 = ReadBody.objectBytes := by
  have small : block36.extract 48 85 ++ block37.extract 0 21 = ReadBody.objectBytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem readObject_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 2352 2389).toByteSlice = .ok (#[],ReadBody.objectBody) := by
  rw [readObject_slice]
  exact ReadBody.object_decoded

theorem intern_slice : bytes.extract 2125 2352 = InternBody.bytes := by
  have small : block33.extract 13 240 ++ block34.extract 0 176 ++ block35.extract 0 112 ++ block36.extract 0 48 = InternBody.bytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem intern_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 2125 2352).toByteSlice = .ok (#[ (3,ValueType.i32) ],InternBody.body) := by
  rw [intern_slice]
  exact InternBody.decoded

theorem eqToken_slice : bytes.extract 2043 2125 = EqTokenBody.bytes := by
  have small : block31.extract 59 141 ++ block32.extract 0 77 ++ block33.extract 0 13 = EqTokenBody.bytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem eqToken_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 2043 2125).toByteSlice = .ok (#[ (1,ValueType.i32) ],EqTokenBody.body) := by
  rw [eqToken_slice]
  exact EqTokenBody.decoded

theorem scan_slice : bytes.extract 1935 2043 = ScanBody.bytes := by
  have small : block30.extract 15 123 ++ block31.extract 0 59 = ScanBody.bytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem scan_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 1935 2043).toByteSlice = .ok (#[ (2,ValueType.i32) ],ScanBody.body) := by
  rw [scan_slice]
  exact ScanBody.decoded

theorem readKey_slice : bytes.extract 1872 1935 = IoBody.readKeyBytes := by
  have small : block29.extract 16 79 ++ block30.extract 0 15 = IoBody.readKeyBytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem readKey_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 1872 1935).toByteSlice = .ok (#[ (1,ValueType.i32) ],IoBody.readKey) := by
  rw [readKey_slice]
  exact IoBody.readKey_decoded

theorem put_slice : bytes.extract 2463 2496 = IoBody.putBytes := by
  have small : block38.extract 31 64 = IoBody.putBytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem put_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 2463 2496).toByteSlice = .ok (#[],IoBody.put) := by
  rw [put_slice]
  exact IoBody.put_decoded


theorem printName_slice : bytes.extract 2496 2549 = PrintBody.nameBytes := by
  have small : block39.extract 0 53 = PrintBody.nameBytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem printName_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 2496 2549).toByteSlice = .ok (#[ (1,ValueType.i32) ],PrintBody.name) := by
  rw [printName_slice]
  exact PrintBody.name_decoded

theorem printObject_slice : bytes.extract 2549 2583 = PrintBody.objectBytes := by
  have small : block39.extract 53 87 ++ block40.extract 0 23 = PrintBody.objectBytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem printObject_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 2549 2583).toByteSlice = .ok (#[],PrintBody.object) := by
  rw [printObject_slice]
  exact PrintBody.object_decoded

theorem printList_slice : bytes.extract 2583 2673 = PrintBody.listBytes := by
  have small : block40.extract 23 113 ++ block41.extract 0 49 = PrintBody.listBytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem printList_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 2583 2673).toByteSlice = .ok (#[ (3,ValueType.i32) ],PrintBody.list) := by
  rw [printList_slice]
  exact PrintBody.list_decoded


theorem field_decode_slice : bytes.extract 527 552 = FieldBody.decodeBytes := by
  have small : block8.extract 15 40 = FieldBody.decodeBytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem field_decode_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 527 552).toByteSlice = .ok (#[],FieldBody.decode) := by
  rw [field_decode_slice]
  exact FieldBody.decode_decoded

theorem field_addr_slice : bytes.extract 552 640 = FieldBody.addrBytes := by
  have small : block8.extract 40 128 ++ block9.extract 0 64 = FieldBody.addrBytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem field_addr_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 552 640).toByteSlice = .ok (#[ (1,ValueType.i32) ],FieldBody.addr) := by
  rw [field_addr_slice]
  exact FieldBody.addr_decoded

theorem field_car_slice : bytes.extract 640 672 = FieldBody.carBytes := by
  have small : block10.extract 0 32 = FieldBody.carBytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem field_car_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 640 672).toByteSlice = .ok (#[ (1,ValueType.i32) ],FieldBody.car) := by
  rw [field_car_slice]
  exact FieldBody.car_decoded

theorem field_cdr_slice : bytes.extract 672 704 = FieldBody.cdrBytes := by
  have small : block10.extract 32 64 = FieldBody.cdrBytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem field_cdr_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 672 704).toByteSlice = .ok (#[ (1,ValueType.i32) ],FieldBody.cdr) := by
  rw [field_cdr_slice]
  exact FieldBody.cdr_decoded

def decoded : Except DecodeError Module := Decoder.decode bytes

/-- Runtime syntax remains optional until complete decoding is proved. -/
def runtime? : Option Module := decoded.toOption

#eval match decoded with
  | .ok m => Except.ok (m.types.length,m.imports.length,m.funcs.length,m.globals.length,m.data.length)
  | .error e => Except.error e

theorem evlis_slice : bytes.extract 1207 1265 = EvalBody.evlisBytes := by
  have small : block18.extract 55 113 ++ block19.extract 0 49 = EvalBody.evlisBytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem evlis_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 1207 1265).toByteSlice = .ok (#[ (4,ValueType.i32) ],EvalBody.evlis) := by
  rw [evlis_slice]
  exact EvalBody.evlis_decoded

theorem eval_slice : bytes.extract 1739 1819 = EvalBody.evalBytes := by
  have small : block27.extract 11 91 ++ block28.extract 0 27 = EvalBody.evalBytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem eval_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 1739 1819).toByteSlice = .ok (#[ (1,ValueType.i32) ],EvalBody.eval) := by
  rw [eval_slice]
  exact EvalBody.eval_decoded

theorem assoc_slice : bytes.extract 776 866 = BindingBody.assocBytes := by
  have small : block12.extract 8 98 ++ block13.extract 0 34 = BindingBody.assocBytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem assoc_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 776 866).toByteSlice = .ok (#[ (4,ValueType.i32) ],BindingBody.assoc) := by
  rw [assoc_slice]
  exact BindingBody.assoc_decoded

theorem pairlis_slice : bytes.extract 866 960 = BindingBody.pairlisBytes := by
  have small : block13.extract 34 128 ++ block14.extract 0 64 = BindingBody.pairlisBytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem pairlis_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 866 960).toByteSlice = .ok (#[ (5,ValueType.i32) ],BindingBody.pairlis) := by
  rw [pairlis_slice]
  exact BindingBody.pairlis_decoded

theorem evcon_slice : bytes.extract 1265 1353 = EvalCallBody.evconBytes := by
  have small : block19.extract 49 137 ++ block20.extract 0 73 ++ block21.extract 0 9 = EvalCallBody.evconBytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem evcon_binary_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 1265 1353).toByteSlice = .ok (#[ (4,ValueType.i32) ],EvalCallBody.evcon) := by
  rw [evcon_slice]; exact EvalCallBody.evcon_decoded

theorem apply_slice : bytes.extract 1353 1634 = EvalCallBody.applyBytes := by
  have small : block21.extract 9 290 ++ block22.extract 0 226 ++ block23.extract 0 162 ++ block24.extract 0 98 ++ block25.extract 0 34 = EvalCallBody.applyBytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem apply_binary_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 1353 1634).toByteSlice = .ok (#[ (7,ValueType.i32) ],EvalCallBody.apply) := by
  rw [apply_slice]; exact EvalCallBody.apply_decoded

theorem application_slice : bytes.extract 1634 1671 = EvalCallBody.applicationBytes := by
  have small : block25.extract 34 71 ++ block26.extract 0 7 = EvalCallBody.applicationBytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem application_binary_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 1634 1671).toByteSlice = .ok (#[ (3,ValueType.i32) ],EvalCallBody.application) := by
  rw [application_slice]; exact EvalCallBody.application_decoded

theorem dynamic_slice : bytes.extract 1671 1739 = EvalCallBody.dynamicBytes := by
  have small : block26.extract 7 75 ++ block27.extract 0 11 = EvalCallBody.dynamicBytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

theorem dynamic_binary_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    (bytes.extract 1671 1739).toByteSlice = .ok (#[ (2,ValueType.i32) ],EvalCallBody.dynamic) := by
  rw [dynamic_slice]; exact EvalCallBody.dynamic_decoded

def interpreterGlobalsBytes : ByteArray := ⟨#[12,127,0,65,0,11,127,1,65,0,11,127,1,65,222,3,11,127,1,65,192,132,61,11,127,1,65,0,11,127,1,65,192,132,61,11,127,1,65,128,128,2,11,127,1,65,0,11,127,1,65,0,11,127,1,65,0,11,127,1,65,0,11,127,1,65,0,11]⟩
theorem interpreterGlobals_slice : bytes.extract 212 280=interpreterGlobalsBytes := by
  have small : block3.extract 20 88 ++ block4.extract 0 24=interpreterGlobalsBytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

def interpreterTablesBytes : ByteArray := ⟨#[1,112,0,0]⟩
theorem interpreterTables_slice : bytes.extract 199 203=interpreterTablesBytes := by
  have small : block3.extract 7 11=interpreterTablesBytes := by decide +kernel
  rw [← small]
  simp [bytes,ByteArray.extract_append,ByteArray.size_append,block0_size,block1_size,block2_size,block3_size,block4_size,block5_size,block6_size,block7_size,block8_size,block9_size,block10_size,block11_size,block12_size,block13_size,block14_size,block15_size,block16_size,block17_size,block18_size,block19_size,block20_size,block21_size,block22_size,block23_size,block24_size,block25_size,block26_size,block27_size,block28_size,block29_size,block30_size,block31_size,block32_size,block33_size,block34_size,block35_size,block36_size,block37_size,block38_size,block39_size,block40_size,block41_size,block42_size,block43_size,block44_size,block45_size,block46_size,block47_size,block48_size,block49_size,block50_size,block51_size,block52_size,block53_size,block54_size,block55_size,block56_size,block57_size,block58_size,block59_size,block60_size,block61_size,block62_size,block63_size,block64_size,block65_size,block66_size,block67_size,block68_size,block69_size,block70_size,block71_size,extract_after_size]

end SectorLisp.WasmBridge.Binary
#print axioms SectorLisp.WasmBridge.Binary.byte_count

#print axioms SectorLisp.WasmBridge.Binary.alloc_slice

#print axioms SectorLisp.WasmBridge.Binary.alloc_decoded

#print axioms SectorLisp.WasmBridge.Binary.require_slice
#print axioms SectorLisp.WasmBridge.Binary.require_decoded

#print axioms SectorLisp.WasmBridge.Binary.tick_slice
#print axioms SectorLisp.WasmBridge.Binary.tick_decoded

#print axioms SectorLisp.WasmBridge.Binary.ensure_slice
#print axioms SectorLisp.WasmBridge.Binary.ensure_decoded

#print axioms SectorLisp.WasmBridge.Binary.copy_slice
#print axioms SectorLisp.WasmBridge.Binary.copy_decoded

#print axioms SectorLisp.WasmBridge.Binary.collect_slice
#print axioms SectorLisp.WasmBridge.Binary.collect_decoded

#print axioms SectorLisp.WasmBridge.Binary.emitByte_slice
#print axioms SectorLisp.WasmBridge.Binary.emitByte_decoded

#print axioms SectorLisp.WasmBridge.Binary.emitCharacter_slice
#print axioms SectorLisp.WasmBridge.Binary.emitCharacter_decoded

#print axioms SectorLisp.WasmBridge.Binary.readKey_slice
#print axioms SectorLisp.WasmBridge.Binary.readKey_decoded

#print axioms SectorLisp.WasmBridge.Binary.put_slice
#print axioms SectorLisp.WasmBridge.Binary.put_decoded

#print axioms SectorLisp.WasmBridge.Binary.printName_slice
#print axioms SectorLisp.WasmBridge.Binary.printName_decoded

#print axioms SectorLisp.WasmBridge.Binary.printObject_slice
#print axioms SectorLisp.WasmBridge.Binary.printObject_decoded

#print axioms SectorLisp.WasmBridge.Binary.printList_slice
#print axioms SectorLisp.WasmBridge.Binary.printList_decoded

#print axioms SectorLisp.WasmBridge.Binary.field_decode_slice
#print axioms SectorLisp.WasmBridge.Binary.field_decode_decoded

#print axioms SectorLisp.WasmBridge.Binary.field_addr_slice
#print axioms SectorLisp.WasmBridge.Binary.field_addr_decoded

#print axioms SectorLisp.WasmBridge.Binary.field_car_slice
#print axioms SectorLisp.WasmBridge.Binary.field_car_decoded

#print axioms SectorLisp.WasmBridge.Binary.field_cdr_slice
#print axioms SectorLisp.WasmBridge.Binary.field_cdr_decoded

#print axioms SectorLisp.WasmBridge.Binary.scan_slice
#print axioms SectorLisp.WasmBridge.Binary.scan_decoded

#print axioms SectorLisp.WasmBridge.Binary.eqToken_slice
#print axioms SectorLisp.WasmBridge.Binary.eqToken_decoded

#print axioms SectorLisp.WasmBridge.Binary.intern_slice
#print axioms SectorLisp.WasmBridge.Binary.intern_decoded

#print axioms SectorLisp.WasmBridge.Binary.readObject_slice
#print axioms SectorLisp.WasmBridge.Binary.readObject_decoded

#print axioms SectorLisp.WasmBridge.Binary.readList_slice
#print axioms SectorLisp.WasmBridge.Binary.readList_decoded

#print axioms SectorLisp.WasmBridge.Binary.readValue_slice
#print axioms SectorLisp.WasmBridge.Binary.readValue_decoded

#print axioms SectorLisp.WasmBridge.Binary.evlis_slice
#print axioms SectorLisp.WasmBridge.Binary.evlis_decoded
#print axioms SectorLisp.WasmBridge.Binary.eval_slice
#print axioms SectorLisp.WasmBridge.Binary.eval_decoded

#print axioms SectorLisp.WasmBridge.Binary.assoc_slice

#print axioms SectorLisp.WasmBridge.Binary.assoc_decoded

#print axioms SectorLisp.WasmBridge.Binary.pairlis_slice

#print axioms SectorLisp.WasmBridge.Binary.pairlis_decoded

#print axioms SectorLisp.WasmBridge.Binary.evcon_slice
#print axioms SectorLisp.WasmBridge.Binary.evcon_binary_decoded
#print axioms SectorLisp.WasmBridge.Binary.apply_slice
#print axioms SectorLisp.WasmBridge.Binary.apply_binary_decoded
#print axioms SectorLisp.WasmBridge.Binary.application_slice
#print axioms SectorLisp.WasmBridge.Binary.application_binary_decoded
#print axioms SectorLisp.WasmBridge.Binary.dynamic_slice
#print axioms SectorLisp.WasmBridge.Binary.dynamic_binary_decoded
#print axioms SectorLisp.WasmBridge.Binary.interpreterGlobals_slice
#print axioms SectorLisp.WasmBridge.Binary.interpreterTables_slice
