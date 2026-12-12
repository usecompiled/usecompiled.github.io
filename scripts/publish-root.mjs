import { cpSync, rmSync } from "node:fs";

rmSync("_astro", { recursive: true, force: true });
cpSync("dist", ".", { recursive: true });
